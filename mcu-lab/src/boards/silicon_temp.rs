//! Shared ESP-IDF internal silicon die temperature sensor driver.
//!
//! Available on ESP32 variants with a calibrated hardware temperature sensor
//! (`SOC_TEMP_SENSOR_SUPPORTED`, including ESP32-C3 and ESP32-S3). Classic
//! ESP32 has no calibrated `driver/temperature_sensor.h` peripheral and
//! inherits the default `Board::read_silicon_temp_mc() -> None`.

use anyhow::{anyhow, Result};
use esp_idf_svc::sys::{
    temperature_sensor_config_t, temperature_sensor_disable, temperature_sensor_enable,
    temperature_sensor_get_celsius, temperature_sensor_handle_t, temperature_sensor_install,
    temperature_sensor_uninstall, ESP_OK,
};
use log::warn;

/// Default calibrated measurement range (-10 °C to 80 °C, ±1 °C accuracy on ESP32-C3/S3).
const RANGE_MIN_C: i32 = -10;
const RANGE_MAX_C: i32 = 80;

/// Owned handle to the SoC's internal silicon temperature sensor.
pub struct SiliconTempSensor {
    handle: temperature_sensor_handle_t,
}

impl SiliconTempSensor {
    /// Install and enable the internal temperature sensor in the -10 °C..80 °C range.
    pub fn init() -> Result<Self> {
        // SAFETY: `temperature_sensor_config_t` is a POD C struct; zero-initializing sets
        // `clk_src = TEMPERATURE_SENSOR_CLK_SRC_DEFAULT` (0) and `flags = 0`.
        let mut cfg: temperature_sensor_config_t = unsafe { core::mem::zeroed() };
        cfg.range_min = RANGE_MIN_C;
        cfg.range_max = RANGE_MAX_C;

        let mut handle: temperature_sensor_handle_t = core::ptr::null_mut();
        // SAFETY: `cfg` and `handle` are valid stack pointers for the duration of the call.
        let err = unsafe { temperature_sensor_install(&cfg, &mut handle) };
        if err != ESP_OK || handle.is_null() {
            return Err(anyhow!("temperature_sensor_install failed (err={err})"));
        }

        // SAFETY: `handle` was just returned by `temperature_sensor_install`.
        let err = unsafe { temperature_sensor_enable(handle) };
        if err != ESP_OK {
            // SAFETY: Clean up installed handle on enable failure.
            unsafe {
                let _ = temperature_sensor_uninstall(handle);
            }
            return Err(anyhow!("temperature_sensor_enable failed (err={err})"));
        }

        Ok(Self { handle })
    }

    /// Best-effort initializer that logs a warning and returns `None` instead of failing boot.
    pub fn try_init() -> Option<Self> {
        match Self::init() {
            Ok(sensor) => Some(sensor),
            Err(err) => {
                warn!("silicon_temp: unavailable: {err:#}");
                None
            }
        }
    }

    /// Read the current silicon die temperature in millidegrees Celsius (`42_350` = 42.35 °C).
    pub fn read_mc(&mut self) -> Option<i32> {
        let mut celsius: f32 = 0.0;
        // SAFETY: `self.handle` is an enabled sensor handle and `celsius` is a valid out pointer.
        let err = unsafe { temperature_sensor_get_celsius(self.handle, &mut celsius) };
        if err != ESP_OK || !celsius.is_finite() {
            warn!("silicon_temp: read failed (err={err})");
            return None;
        }
        Some((celsius * 1000.0).round() as i32)
    }
}

impl Drop for SiliconTempSensor {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            // SAFETY: Disable and uninstall the handle owned exclusively by `self`.
            unsafe {
                let _ = temperature_sensor_disable(self.handle);
                let _ = temperature_sensor_uninstall(self.handle);
            }
            self.handle = core::ptr::null_mut();
        }
    }
}
