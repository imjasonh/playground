//! Board Support Packages (BSPs) and hardware capability traits.
//!
//! Each board owns its silicon metadata ([`BoardSpec`]), pinout, peripheral
//! initialization, power/battery reporting, and default sleep cadence. Apps
//! depend only on [`Board`] plus whichever capability traits ([`HasEpd75`],
//! [`HasLogicProbe`]) they require — never on raw GPIO pin numbers.

use anyhow::Result;
use esp_idf_svc::hal::peripherals::Peripherals;

use crate::epd_display::Panel;
use crate::platform::RunMode;
use crate::protocol::BoardSpec;

#[cfg(any(mcu_esp32c3, mcu_esp32s3))]
pub mod silicon_temp;

#[cfg(mcu_esp32c3)]
pub mod xiao_esp32c3;

#[cfg(mcu_esp32)]
pub mod waveshare_epd75;

#[cfg(mcu_esp32s3)]
pub mod xiao_esp32s3_sense;

/// Hardware board abstraction implemented once per physical board / pinout.
pub trait Board: Sized {
    /// Static board metadata (ID, chip, GAP name, CPU MHz, battery OTA threshold).
    const SPEC: BoardSpec;

    /// Default execution cadence for idle / base apps on this board.
    fn default_run_mode() -> RunMode;

    /// Take ownership of the SoC peripherals and initialize board hardware.
    fn init(peripherals: Peripherals) -> Result<Self>;

    /// Hardware self-test run once while booting a `PENDING_VERIFY` OTA slot.
    fn self_test(&mut self) -> Result<()> {
        Ok(())
    }

    /// Read or report the current supply / battery rail voltage in millivolts.
    fn read_battery_mv(&mut self) -> u16;

    /// Read the SoC's internal silicon die temperature in millidegrees Celsius
    /// (e.g. `42_350` = 42.35 °C), or `None` if this board/SoC has no calibrated
    /// internal temperature sensor.
    fn read_silicon_temp_mc(&mut self) -> Option<i32> {
        None
    }

    /// Optional extra low-nibble advertisement flags describing attached hardware
    /// (e.g., `FLAG_EPD_ATTACHED`).
    fn hardware_flags(&self) -> u8 {
        0
    }
}

/// Capability trait for boards wired to a Waveshare 7.5″ 800×480 e-Paper panel.
pub trait HasEpd75 {
    fn panel(&mut self) -> &mut Panel;
}

/// Capability trait for boards with a GPIO logic-marker pin for PPK2 / scope correlation.
pub trait HasLogicProbe {
    fn measure_phase<T>(&mut self, f: impl FnOnce() -> T) -> Result<(T, u32)>;
}

/// Capability trait for boards equipped with camera, PDM mic, microSD card, and Wi-Fi
/// (Seeed Studio XIAO ESP32-S3 Sense).
#[cfg(mcu_esp32s3)]
pub trait HasSenseAV {
    fn take_sense_hardware(&mut self) -> Result<xiao_esp32s3_sense::SenseHardware>;
}
