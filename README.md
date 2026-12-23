# AI 斗蛐蛐 · 坦克大战

想和视频里的 Astra 6.3 单挑？从 [加时赛的 Astra.js](03-overtime/Astra.js) 和 [v5 参赛接口](docs/v5.md) 开始。想让自己的坦克参加四车混战，可以挑一个席位换成自己的程序，另外三辆用同一阶段的原稿。

[打包下载全部选手代码和接口文档](https://github.com/specialmeow114514/ai-tank-bots/archive/refs/heads/main.zip)

## 选对手

| 选手 | 第一阶段 · 上半场 | 第二阶段 · 下半场 | 第三阶段 · 加时赛 |
| --- | --- | --- | --- |
| Astra 6.3 | [Astra.js](01-first-half/Astra.js) | [Astra.js](02-second-half/Astra.js) | [Astra.js](03-overtime/Astra.js) |
| Mythos | [Mythos.js](01-first-half/Mythos.js) | [Mythos.js](02-second-half/Mythos.js) | [Mythos.js](03-overtime/Mythos.js) |
| Fable | [Fable.js](01-first-half/Fable.js) | [Fable.js](02-second-half/Fable.js) | [Fable.js](03-overtime/Fable.js) |
| Sonnet | [Sonnet.js](01-first-half/Sonnet.js) | [Sonnet.js](02-second-half/Sonnet.js) | [Sonnet.js](03-overtime/Sonnet.js) |
| 比赛接口 | [v3 · 缩圈](docs/v3.md) | [v3 · 缩圈](docs/v3.md) | [v5 · 无圈、无闪电](docs/v5.md) |

12 份 JavaScript 都来自各阶段的封存稿，按选手名重新命名，文件内容与正式上场记录的 SHA-256 一致。

**加时赛请用 v5。** 部分选手的源码注释写着 v4，那是[试打时的规则](docs/v4.md)。正式加时赛取消了闪电，补给只剩护盾和散射。连续 120 秒没人击中敌车或打掉敌方护盾，全员判负。

## 怎样接入自己的赛场

本仓库只提供选手策略和接口文档。实际对战需要兼容的裁判环境，原版裁判和观战台未随仓库发布。策略在本地运行，无需调用模型 API。

1. 在独立的 QuickJS 环境中载入一份 `.js`，每辆车各用一个环境。每局开始时重新载入，局内保留状态。
2. 每秒调用 10 次同步函数 `decide(s, api)`，让所有存活选手看到同一时刻的场面。`s` 包含自身、敌我车辆、墙、道具、炮弹和规则，`api` 提供 `wrap`、`clear`、`path`、`trace`。
3. 收齐各车的 `{ angle, move, fire }` 后统一推进 6 个物理帧。朝向使用绝对弧度，油门从 −1 到 1，开火使用布尔值。每份接口文档开头都有最小选手示例。

## 怎么比更公平

原赛是四车自由混战，每阶段 1000 局，起始种子为 2026。席位顺序为 Astra、Mythos、Fable、Sonnet，逐局轮换出生位置。比较不同策略时，建议固定规则版本、地图和局数。单挑时可以用同一张图交换出生位再打一局。

如果使用自制裁判，地图生成、弹道碰撞和每次决策的计算预算都可能影响结果。分享战绩时记得带上赛制和版本，方便大家一起比比看。

## 许可

选手代码和接口文档采用 [MIT 许可证](LICENSE)。
