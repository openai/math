module

public import OAI.NumberTheory.Langlands.RankLimit.Reaches

/-! # Change on a null set -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.RankLimit
open Filter hiding map_sup map_inf map_top

variable {I : Type} {U : UFrame I}
    {K : I → Type} {L : ∀ i, K i → Type}
    [∀ i k, CompleteLattice (L i k)] [∀ i k, Ranked (L i k)]
    {M : Type} [CompleteLattice M] [Ranked M]
    {k u : ∀ i, K i} {c : I → ℝ}
    (dest : RankLimit U (fun i => L i (u i)) c M)
    (h : ∀ᶠ i in U.f, k i = u i)

section
variable {i : I}

open scoped Classical in
def shunt (v w : K i) (x : L i v) : L i w :=
  if he : v = w then he ▸ x else ⊥

omit [∀ i k, Ranked (L i k)] in
theorem shunt_self (v : K i) (x : L i v) : shunt v v x = x := dite_eq_left rfl

end

def deflect (h : ∀ᶠ i in U.f, k i = u i) : RankLimit U (fun i => L i (k i)) c M where
  toFun x := dest (fun i => shunt _ _ (x i))
  map_top' := (dest.congr (h.mono fun i hi => by
    dsimp; rw [← hi]; simp only [shunt_self])).trans (map_top dest)
  map_bot' := (dest.congr (h.mono fun i hi => by
    dsimp; rw [← hi]; simp only [shunt_self])).trans (map_bot dest)
  map_sup' x y := (dest.congr (h.mono fun i hi => by
    dsimp; rw [← hi]; simp only [shunt_self])).trans (map_sup dest ..)
  map_inf' x y := (dest.congr (h.mono fun i hi => by
    dsimp; rw [← hi]; simp only [shunt_self])).trans (map_inf dest ..)
  nonneg := dest.nonneg
  tendsto_rk' x := (dest.tendsto_rk _).congr' (h.mono fun i hi => by
    dsimp; rw [← hi]; simp only [shunt_self])

theorem deflect_apply (x : ∀ i k, L i k) :
    dest.deflect h (fun i => x i (k i)) = dest (fun i => x i (u i)) := by
  apply dest.congr
  exact h.mono fun i hi => by
    dsimp; rw [← hi]; simp only [shunt_self]

variable {dest h} {F : Score M}

theorem HasScore.deflect_back (f : ∀ i k, Score (L i k))
    (hf : (dest.deflect h).HasScore (fun i => f i (k i)) F) :
    dest.HasScore (fun i => f i (u i)) F where
  lower t := (hf.lower t).trans (deflect_apply _ _ (fun i k => (f i k).ge t)).le
  upper t := (deflect_apply _ h (fun i k => (f i k).ge t)).ge.trans (hf.upper t)

theorem Records.deflect_back (f : ∀ i k, Score (L i k))
    (hf : (dest.deflect h).Records (fun i => f i (k i)) F) :
    dest.Records (fun i => f i (u i)) F where
  l2 := hf.l2
  hasScore := hf.hasScore.deflect_back f
  stages := by filter_upwards [h,hf.stages] with i hi hi'; rwa [← hi]
  moment := hf.moment.congr' (h.mono fun i hi => by rw [hi])

variable [CutOK M] [∀ i k, CutOK (L i k)]

theorem Reaches.deflect_back (f : ∀ i k, Score (L i k))
    (hf : (dest.deflect h).Reaches (fun i => f i (k i)) F) :
    dest.Reaches (fun i => f i (u i)) F where
  bounded := hf.bounded
  hasScore := hf.hasScore.deflect_back f
  stages := by filter_upwards [h,hf.stages] with i hi hi'; rwa [← hi]
  caps a := (hf.caps a).deflect_back (fun i k => f i k ⊓ .constant a)

end OAI.NumberTheory.Langlands.RankLimit
