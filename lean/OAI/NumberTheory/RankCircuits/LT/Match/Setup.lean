module
public import OAI.NumberTheory.RankCircuits.LT.Match.Score
public import OAI.NumberTheory.RankCircuits.LT.Match.Prism

/-! Paired side data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

namespace Key

lemma under_fiber {j k : Key E S} (ns : ¬ t.Split (j.under t.i).v)
    (h : k.under t.i = j.under t.i) : k = j := by
  have eq := one_above t (w:=j.v) rfl ns
  apply loc_inj
  exact eq.subset (congrArg loc h)

lemma above (j : Key E S) :
    j.loc ∈ Place.under t.i ⁻¹' {(j.under t.i).loc} := rfl

end Key

structure Setup (t : Flight F E) (S : Set Nat.Primes) where
  freq : Key E S → ℂ
  esc : Key E S
  dark : ¬ t.Split (esc.under t.i).v
  good {p} : p ∈ S → Good E p
  cofin : S ∈ cofinite
  C : Amp (Ade E)ˣ
  cap : Cap 1 Set.univ C
  carried : Cap (t.d * 1) (Set.range t.NAU) (carry t C)
  W : Parcel E
  V : Parcel F
  padUp : Pad S W
  padDown : Pad S V
  padMatch : t.Matches W V

namespace Setup
variable (p : Setup t S)

def score : Score E S where
  freq := p.freq
  plain j := t.Split (j.under t.i).v
  esc := p.esc
  dark := p.dark

def up : Side p.score E where
  dest := id
  arch := id
  arch_onto := Function.surjective_id
  only := id
  k _ := 1
  kpos _ := Nat.one_pos
  short _ := rfl
  size _ := (pow_one _).symm
  σ := t.job
  stable := t.nonsplit_job rfl p.dark
  s := 1
  pos := one_pos
  H := Set.univ
  C := p.C
  cap := p.cap
  reach _ := trivial
  W := p.W
  pad := p.padUp
  good j := p.good j.mem

def down : Side p.score F where
  dest := Key.under t.i
  arch := Spot.under t.i
  arch_onto := Spot.under_surjective _
  only := Key.under_fiber p.dark
  k j := t.stretch (j.under t.i).v
  kpos _ := by rw [Flight.stretch]; split; exact Nat.one_pos; exact t.prime.pos
  short h := ite_eq_left h
  size j := by
    unfold Spot.size
    rw [t.deg (w:=j.v) rfl, pow_mul]
    rfl
  σ := RingHom.id F
  stable := by simp
  s := t.d * 1
  pos := mul_pos (by exact_mod_cast t.prime.pos) one_pos
  H := Set.range t.NAU
  C := carry t p.C
  cap := p.carried
  reach j := ⟨_, t.NAU_P (w:=j.v) rfl⟩
  W := p.V
  pad := p.padDown
  good j := (p.good j.mem).under t.i

lemma down_spin : ⇑p.down.spin = id := by
  funext g
  change Ade.mapG (RingHom.id F) g = g
  have h (a : XL.Seed.Emb F) : a.comp (RingHom.id F) = a := by ext; simp
  ext <;> simp [Ade.mapG,h]

lemma inert_k {j} (hj : ¬ p.score.plain j) : p.down.k j = t.d := ite_eq_right hj

lemma above_esc :
    Place.under t.i ⁻¹' {p.down.e.loc} = {p.up.e.loc} :=
  one_above t (w:=p.esc.v) rfl p.dark

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
