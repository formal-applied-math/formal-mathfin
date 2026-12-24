/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLibTest.Automation
public import MathFinLibTest.Builder
public import MathFinLibTest.CreditGrid
public import MathFinLibTest.Manual
public import MathFinLibTest.MarketFTAP
public import MathFinLibTest.PortfolioRisk
public import MathFinLibTest.Readme
public import MathFinLibTest.RiskRepresentation
public import MathFinLibTest.TerminalClaim

/-!
# Tests of the public API

Checks that the library's advertised statements reach a downstream project unchanged, built by
default with `lake build`. Nothing in `MathFinLib/` imports them.
-/
