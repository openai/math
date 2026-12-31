module

public import OAI.NumberTheory.Langlands.RibbonAPI
import OAI.CategoryTheory.Langlands.RibbonGr.RibbonProof

open OAI.CategoryTheory.Langlands

public theorem OAI.NumberTheory.Langlands.Ribbon.api : Ribbon.API :=
  RibbonGr.prove
