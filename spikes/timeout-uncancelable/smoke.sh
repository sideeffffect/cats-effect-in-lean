#!/bin/sh
cd "$(dirname "$0")" && exec scala-cli run Smoke.scala --main-class Smoke -- "$@"
