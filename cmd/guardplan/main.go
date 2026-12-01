// guardplan 是防护配置变更规划器的命令行入口，逻辑全部在 guard 包中。
package main

import (
	"os"

	guard "example.invalid/local-fixture/guard"
)

func main() {
	os.Exit(guard.Main(os.Args[1:]))
}
