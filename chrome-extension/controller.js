import { DILOCO_UI_URL } from "./background_diloco.js";
import { decodeBase64, menuTitle, textToCopy } from "./base64.js";
import {
  BADGE_COLOR,
  BADGE_TEXT_COLOR,
  actionTitle,
  badgeText,
  duplicateTabIds,
} from "./duplicates.js";
import { groupingPlan } from "./tab_insights.js";
import { copyTitle, urlsText } from "./tab_urls.js";

// Chrome 150 added the "tab" context. Older Chrome rejects it, and the
// toolbar button still closes the same tabs. The selection item is separate.
// It stays hidden until the highlighted text is base64. Chrome builds the
// menu from items that already exist, so the content script reports the
// selection before the right-click, and the copy item counts the selected
// tabs whenever the selection or the focused window changes.
const MENU_ID = "close-duplicates";
const COPY_ID = "copy-tab-urls";
const DECODE_ID = "decode-base64";
const HIDDEN_DECODE_TITLE = "Decoded";
// The left click closes duplicates, so the side panel opens from the toolbar
// button's right-click menu instead of a popup.
const INSIGHTS_ID = "tab-insights";
const DILOCO_MENU_ID = "diloco-dashboard";
// The badge is the duplicate count. A tab insights plan the panel hasn't
// shown turns it green, and shows a dot when there are no duplicates.
const READY_BADGE = "•";
const READY_BADGE_COLOR = "#188038";

function errorText(error) {
  if (error && typeof error.message === "string") {
    return error.message;
  }
  return String(error);
}

function frameKey(sender) {
  let tabId = "none";
  let frameId = "0";
  if (sender && sender.tab && typeof sender.tab.id === "number") {
    tabId = String(sender.tab.id);
  }
  if (sender && typeof sender.frameId === "number") {
    frameId = String(sender.frameId);
  }
  return `${tabId}:${frameId}`;
}

function createTabMenuSync(api, id) {
  let menuUnsupported = false;
  return async function syncMenu(title, visible) {
    if (!api.contextMenus || menuUnsupported) {
      return;
    }
    try {
      await api.contextMenus.update(id, { title, visible });
      return;
    } catch (error) {
      if (!errorText(error).includes("Cannot find menu item")) {
        console.error(error);
        return;
      }
    }
    try {
      await api.contextMenus.create({
        id,
        title,
        contexts: ["tab"],
        visible,
      });
    } catch (error) {
      const message = errorText(error);
      if (message.includes("duplicate id")) {
        return;
      }
      menuUnsupported = true;
      console.error(error);
    }
  };
}

function createDecodeSync(api) {
  let unsupported = false;
  let menuTail = Promise.resolve();

  function enqueueMenu(task) {
    const run = menuTail.then(task);
    const settled = run.then(
      () => {},
      (error) => {
        console.error(error);
      },
    );
    menuTail = settled;
    return settled;
  }

  async function writeDecodeMenu(visible, title) {
    if (!api.contextMenus || unsupported) {
      return;
    }
    try {
      await api.contextMenus.update(DECODE_ID, { title, visible });
      return;
    } catch (error) {
      if (!errorText(error).includes("Cannot find menu item")) {
        console.error(error);
        return;
      }
    }
    if (!visible) {
      return;
    }
    try {
      await api.contextMenus.create({
        id: DECODE_ID,
        title,
        contexts: ["selection"],
        visible,
      });
    } catch (error) {
      const message = errorText(error);
      if (message.includes("duplicate id")) {
        await api.contextMenus.update(DECODE_ID, { title, visible });
        return;
      }
      unsupported = true;
      console.error(error);
    }
  }

  function setDecodeMenu(visible, title) {
    return enqueueMenu(() => writeDecodeMenu(visible, title));
  }

  function ensureDecodeMenu() {
    return enqueueMenu(async () => {
      if (!api.contextMenus || unsupported) {
        return;
      }
      try {
        await api.contextMenus.create({
          id: DECODE_ID,
          title: HIDDEN_DECODE_TITLE,
          contexts: ["selection"],
          visible: false,
        });
      } catch (error) {
        const message = errorText(error);
        if (message.includes("duplicate id")) {
          return;
        }
        unsupported = true;
        console.error(error);
      }
    });
  }

  return { setDecodeMenu, ensureDecodeMenu };
}

async function ensureInsightsMenu(api) {
  if (!api.contextMenus || !api.sidePanel) {
    return;
  }
  try {
    await api.contextMenus.create({
      id: INSIGHTS_ID,
      title: "Tab insights",
      contexts: ["action"],
    });
  } catch (error) {
    if (!errorText(error).includes("duplicate id")) {
      console.error(error);
    }
  }
}

async function ensureDilocoMenu(api) {
  if (!api.contextMenus) {
    return;
  }
  try {
    await api.contextMenus.create({
      id: DILOCO_MENU_ID,
      title: "DiLoCo dashboard",
      contexts: ["action"],
    });
  } catch (error) {
    if (!errorText(error).includes("duplicate id")) {
      console.error(error);
    }
  }
}

function openInsights(api, tab) {
  if (!api.sidePanel || !tab || typeof tab.windowId !== "number") {
    return Promise.resolve();
  }
  return api.sidePanel.open({ windowId: tab.windowId }).then(
    () => {},
    (error) => {
      console.error(error);
    },
  );
}

function openDilocoDashboard(api) {
  if (!api.tabs || typeof api.tabs.create !== "function") {
    return Promise.resolve();
  }
  return api.tabs.create({ url: DILOCO_UI_URL }).then(
    () => {},
    (error) => {
      console.error(error);
    },
  );
}

async function copyText(api, text) {
  const offscreen = api.offscreen;
  if (!offscreen || typeof offscreen.createDocument !== "function") {
    throw new Error("clipboard offscreen API is missing");
  }
  let open = false;
  if (typeof offscreen.hasDocument === "function") {
    open = await offscreen.hasDocument();
  }
  if (!open) {
    try {
      await offscreen.createDocument({
        url: "offscreen.html",
        reasons: ["CLIPBOARD"],
        justification: "Copy decoded base64 text and tab URLs to the clipboard.",
      });
    } catch (error) {
      const message = errorText(error);
      if (!message.includes("Only a single offscreen")) {
        throw error;
      }
    }
  }
  await api.runtime.sendMessage({
    target: "offscreen-clipboard",
    type: "copy",
    text,
  });
}

// savedPlan reads the last tab insights analysis. ready means the panel
// hasn't shown it yet and it would still group at least one open tab.
async function savedPlan(api, tabs) {
  if (!api.storage) {
    return { likely: 0, ready: false };
  }
  const { insights, seen } = await api.storage.local.get(["insights", "seen"]);
  if (!insights) {
    return { likely: 0, ready: false };
  }
  const open = new Set(tabs.map((tab) => tab.id));
  const picks = insights.insights.close.map((pick) => pick.entry);
  const likely = picks.filter((entry) => open.has(entry.id)).length;
  const unseen = insights.at !== seen;
  const ready = unseen && groupingPlan(insights.insights.topics, picks, tabs).length > 0;
  return { likely, ready };
}

async function showCount(api, tabs, syncMenu) {
  const count = duplicateTabIds(tabs).length;
  const { likely, ready } = await savedPlan(api, tabs);
  const parts = [actionTitle(count)];
  if (ready) {
    parts.push("grouping ready");
  }
  if (likely > 0) {
    parts.push(`${likely} likely close`);
  }
  let text = badgeText(count);
  if (ready && text === "") {
    text = READY_BADGE;
  }
  await api.action.setBadgeBackgroundColor({ color: ready ? READY_BADGE_COLOR : BADGE_COLOR });
  await api.action.setBadgeTextColor({ color: BADGE_TEXT_COLOR });
  await api.action.setBadgeText({ text });
  await api.action.setTitle({ title: parts.join(" · ") });
  await syncMenu(actionTitle(count), count > 0);
}

export function start(api) {
  const syncMenu = createTabMenuSync(api, MENU_ID);
  const syncCopyMenu = createTabMenuSync(api, COPY_ID);
  const decodeMenu = createDecodeSync(api);
  let tail = Promise.resolve();
  let selectionTail = Promise.resolve();
  let copyTail = Promise.resolve();
  let owner = null;
  let pending = null;

  function enqueue(task) {
    const run = tail.then(task);
    tail = run.then(
      (value) => value,
      (error) => {
        console.error(error);
        return error;
      },
    );
    return run;
  }

  function enqueueSelection(task) {
    const run = selectionTail.then(task);
    const settled = run.then(
      () => {},
      (error) => {
        console.error(error);
      },
    );
    selectionTail = settled;
    return settled;
  }

  function refresh() {
    return enqueue(async () => {
      const tabs = await api.tabs.query({});
      await showCount(api, tabs, syncMenu);
    });
  }

  function closeDuplicates() {
    return enqueue(async () => {
      const tabs = await api.tabs.query({});
      const ids = duplicateTabIds(tabs);
      if (ids.length > 0) {
        await api.tabs.remove(ids);
      }
      const after = await api.tabs.query({});
      await showCount(api, after, syncMenu);
      return ids;
    });
  }

  function applySelection(text, key) {
    const decoded = decodeBase64(text);
    let title = null;
    if (decoded !== null) {
      title = menuTitle(decoded);
    }
    if (title === null) {
      // Another frame's empty selection must not clear a decode this frame
      // still owns. After the service worker restarts, nothing owns the item
      // Chrome restored, so a selection that is not base64 hides it.
      if (owner !== null && owner !== key) {
        return Promise.resolve();
      }
      owner = null;
      pending = null;
      return decodeMenu.setDecodeMenu(false, HIDDEN_DECODE_TITLE);
    }
    owner = key;
    pending = decoded;
    return decodeMenu.setDecodeMenu(true, title);
  }

  function copyDecoded(info) {
    let selectionText = "";
    if (info && typeof info.selectionText === "string") {
      selectionText = info.selectionText;
    }
    const text = textToCopy(selectionText, pending);
    if (text === null) {
      return Promise.resolve();
    }
    return copyText(api, text).then(
      () => {},
      (error) => {
        console.error(error);
      },
    );
  }

  function refreshCopyMenu(windowQuery) {
    const run = copyTail.then(async () => {
      const tabs = await api.tabs.query({ highlighted: true, ...windowQuery });
      await syncCopyMenu(copyTitle(tabs.length), true);
    });
    copyTail = run.then(
      () => {},
      (error) => {
        console.error(error);
      },
    );
    return copyTail;
  }

  async function copyUrls(tab) {
    if (!tab) {
      return;
    }
    let highlighted = [];
    if (tab.highlighted === true) {
      highlighted = await api.tabs.query({ highlighted: true, windowId: tab.windowId });
    }
    const text = urlsText(tab, highlighted);
    if (text === "") {
      return;
    }
    try {
      await copyText(api, text);
    } catch (error) {
      console.error(error);
    }
  }

  function onTabUpdated(tabId, changeInfo) {
    if (typeof tabId === "number" && (changeInfo.url || changeInfo.status === "complete")) {
      return refresh();
    }
    return Promise.resolve();
  }

  api.runtime.onInstalled.addListener(() => refresh());
  api.runtime.onStartup.addListener(() => refresh());
  api.tabs.onCreated.addListener(() => refresh());
  api.tabs.onRemoved.addListener(() => refresh());
  api.tabs.onReplaced.addListener(() => refresh());
  api.tabs.onAttached.addListener(() => refresh());
  api.tabs.onDetached.addListener(() => refresh());
  api.tabs.onUpdated.addListener(onTabUpdated);
  api.tabs.onHighlighted.addListener(({ windowId }) => refreshCopyMenu({ windowId }));
  api.windows.onFocusChanged.addListener((windowId) => {
    if (windowId === api.windows.WINDOW_ID_NONE) {
      return Promise.resolve();
    }
    return refreshCopyMenu({ windowId });
  });
  api.action.onClicked.addListener(() => closeDuplicates());
  if (api.storage) {
    api.storage.onChanged.addListener((changes, area) => {
      if (area === "local" && (changes.insights || changes.seen)) {
        return refresh();
      }
      return Promise.resolve();
    });
  }
  if (api.runtime.onMessage) {
    api.runtime.onMessage.addListener((message, sender, sendResponse) => {
      if (!message || message.type !== "selection" || message.target) {
        return;
      }
      const text = typeof message.text === "string" ? message.text : "";
      const key = frameKey(sender);
      if (typeof sendResponse === "function") {
        sendResponse({ ok: true });
      }
      return enqueueSelection(() => applySelection(text, key));
    });
  }
  if (api.contextMenus) {
    api.contextMenus.onClicked.addListener((info, tab) => {
      if (info && info.menuItemId === MENU_ID) {
        return closeDuplicates();
      }
      if (info && info.menuItemId === DECODE_ID) {
        return copyDecoded(info);
      }
      if (info && info.menuItemId === COPY_ID) {
        return copyUrls(tab);
      }
      if (info && info.menuItemId === INSIGHTS_ID) {
        return openInsights(api, tab);
      }
      if (info && info.menuItemId === DILOCO_MENU_ID) {
        return openDilocoDashboard(api);
      }
      return Promise.resolve();
    });
  }
  return Promise.all([
    decodeMenu.ensureDecodeMenu(),
    ensureInsightsMenu(api),
    ensureDilocoMenu(api),
    refreshCopyMenu({ lastFocusedWindow: true }),
  ]).then(() => refresh());
}
