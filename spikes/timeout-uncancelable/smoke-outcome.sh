#!/bin/sh
cd "$(dirname "$0")" && exec scala-cli run Smoke.scala SmokeOutcome.scala --main-class SmokeOutcome -- "$@"
