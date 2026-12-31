module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Stage
public import OAI.NumberTheory.Langlands.FRep.Defs

/-! # Charter: local view -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false

/-- Data of a Weil–Deligne pair. -/
structure Pair (k W : Type) [Field k] [Group W] where
  r : FRep k W
  N : Module.End k r

abbrev GaloisRep (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  FRep (QpBar p) (AbsGal K)

/-- Local theory data. On good (=continuous, and de Rham if v|p)
representations we use ht at isometric embeddings, wd for pairs,
fmap for their morphisms. -/
structure Vista (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {v : FinPlace F} (s : Site v) where
  good : GaloisRep p s.K → Prop
  ht : GaloisRep p s.K → Socket s.K p → Multiset ℤ
  wd : GaloisRep p s.K → Pair (QpBar p) s.W
  fmap {X Y : GaloisRep p s.K} : FRep.Hom X Y → ((wd X).r →ₗ[QpBar p] (wd Y).r)

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
