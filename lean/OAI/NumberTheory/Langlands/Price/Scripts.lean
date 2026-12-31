module

public import OAI.NumberTheory.Langlands.DG.SeqClient
public import OAI.NumberTheory.Langlands.Price.ProfileMap
public import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Priced scripts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {R D T : DGCat.{0}} [Stable D] {S : Diag seq R → Prop}
variable (P : Price D.triCat)

/-- Raw sequences which are strong sequences when displayed by j.
These are the scripts used in generation. -/
def Pres (j : Enh R D) (X : Diag seq R) : Prop := P.StrongSeq (j.comp X)

variable {P} {j : Enh R D}

lemma stable_pres [Stable R] (dc : P.DirectComplete) :
    (seq ⤇ R).triCat.Stable (P.Pres j) :=
  (stable_strongSeq dc).comap (j.post seq).exact

lemma strong_stops {X : Diag seq D} {n : ℕ} (s : seq.Stops n X) : P.StrongSeq X := by
  obtain ⟨u,_,c⟩ := s.cocone
  suffices P.SRC u from this.strong
  refine ⟨c.isConst, fun p => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  have := c.stopped s hi
  exact (P.rcost_iso _ _).symm

lemma pres_stops (n : ℕ) (X : Diag seq R) (s : seq.Stops n X) : P.Pres j X :=
  strong_stops (s.comp j)

/-- A finite profile gives the admissibility criterion for extension. -/
lemma DirectComplete.admits (dc : P.DirectComplete)
    (h : ∀ X, S X → P.FiniteProfile (j.comp X)) : seq.Admits S j := by
  intro X x
  obtain ⟨_,_,c⟩ := (h X x).exists_conv dc
  exact ⟨_,_,c.isColim dc⟩

lemma admits_pres (dc : P.DirectComplete) : seq.Admits (P.Pres j) j :=
  dc.admits (fun _ h => StrongSeq.finite h)

variable [Stable T] {Q : Price T.triCat}

/-- A bounded functor between complete prices realizes any scripts of finite profile. -/
lemma MapBounded.realizes {G : Enh D T} (g : P.MapBounded Q G.h)
    (dc : P.DirectComplete) (qc : Q.DirectComplete)
    (h : ∀ X, S X → P.FiniteProfile (j.comp X)) :
    seq.Realizes S j G :=
  fun X x _ _ c => ((((h X x).conv_iff dc).mpr c).comp g).isColim qc

lemma MapBounded.realizes_pres {G : Enh D T} (g : P.MapBounded Q G.h)
    (dc : P.DirectComplete) (qc : Q.DirectComplete) :
    seq.Realizes (P.Pres j) j G :=
  g.realizes dc qc (fun _ h => StrongSeq.finite h)

omit [Stable D] in
lemma realized_profile {F : Enh R T} {G : Enh D T} (qc : Q.DirectComplete)
    (g : seq.Realizes S j G) (e : G.comp j ≅ F)
    {X} (x : S X) (h : Q.FiniteProfile (F.comp X))
    {Y : Diag seq D} {u : j.comp X ⟶ Y} (c : seq.IsColim u) :
    Q.ProfileConv ((G.post seq).h.map u) := by
  have k : Q.FiniteProfile (G.comp (j.comp X)) := by
    rw [← DGCat.Obj.comp_assoc]
    exact h.iso ((X.pre T).h.mapIso e.symm)
  exact (k.conv_iff qc).mpr (g _ x _ _ c)

omit [Stable D] in
lemma realized_src {F : Enh R T} {G : Enh D T} (qc : Q.DirectComplete)
    (g : seq.Realizes S j G) (e : G.comp j ≅ F)
    {X} (x : S X) (h : Q.StrongSeq (F.comp X))
    {Y : Diag seq D} {u : j.comp X ⟶ Y} (c : seq.IsColim u) :
    Q.SRC ((G.post seq).h.map u) := by
  have k : Q.StrongSeq (G.comp (j.comp X)) := by
    rw [← DGCat.Obj.comp_assoc]
    exact (stable_strongSeq qc).via_iso ((X.pre T).h.mapIso e.symm) h
  exact (k.src_iff qc).mpr (g _ x _ _ c)

end OAI.NumberTheory.Langlands.Price
