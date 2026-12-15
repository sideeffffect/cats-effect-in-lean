#!/bin/sh
cd "$(dirname "$0")" && exec scala-cli run Probe.scala --main-class Probe
