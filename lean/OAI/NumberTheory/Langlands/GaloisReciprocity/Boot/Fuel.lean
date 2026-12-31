module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Registry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Mic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Boot.Snap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Boot

open Langlands

/-!
# Fuelled stations

One scale, with uniform constants inherited from the stem stage
laws. Time bins crossed with arithmetic labels; switch off outside
a slightly wider range than required (left gate open).
-/

open Pitch Fwd Fwd.E

/-- Certificate for an individual station. -/
structure Fuel [PeriodRings] {P : Seed} (R : P.Registry) (d e : ℝ)
    (v : Station P) where
  fit : v.Fit
  budget : v.g.C.Budget v.toScale (v.M^255)
  bin : v.g.Addr → Bin v.m
  π : v.g.K.G →ₜ* P.G v.m
  time (a) : v.stamp a = stamp (bin a)
  label (z : v.g.K.Z) (hz : Packet.ok v.m z.1.toAdd) :
    bin (v.g.C.tag z) = snap v.m z.1.toAdd ∧ v.code (v.g.C.tag z) = π z.2
  rim : Rim.Law v.g.F v.c.mic R.rep ⊥ π d
  energy (b : Box) : (v.g.box .low b).Regular ∧ (v.g.box .low b).energy ≤ e * formatCost b

def limit (m : ℕ) := (m:ℝ)^79 + 1
def strip (m : ℕ) := Set.Ioc (-(limit m)) (limit m)

def pins (m : ℕ) : Finset ℝ := insert (-(limit m)) (insert (limit m) (cuts m))

theorem card_pins (m) : (pins m).card ≤ 2*m^80+1 + 1 + 1 :=
  le_trans (Finset.card_insert_le ..) (Nat.succ_le_succ
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (card_cuts m))))

open Classical

variable {K : Sky} {H : GField} (m : ℕ) (π : K.G →ₜ* H.G)

@[instance_reducible] def mesh : Pixel K where
  Addr := Bin m × H.G
  finite := Fintype.ofFinite _
  tag z := if z.1.toAdd ∈ strip m then (snap m z.1.toAdd, π z.2) else (0,1)
  borel i := by
    apply measurableSet_singleton i |>.preimage
    have ht : Measurable fun z : K.Z => z.1.toAdd := continuous_fst.toAdd.measurable
    exact Measurable.ite (measurableSet_Ioc.preimage ht)
      (((measurable_snap m).comp ht).prodMk (π.continuous.measurable.comp measurable_snd))
      measurable_const

theorem span : (mesh m π).FiniteSpan := by
  refine ⟨limit m, (0,1), fun z hz => ite_eq_right (fun h => hz.not_ge ?_)⟩
  exact abs_le.mpr ⟨h.1.le,h.2⟩

theorem tag (z : K.Z) (hz : Packet.ok m z.1.toAdd) :
    (mesh m π).tag z = (snap m z.1.toAdd, π z.2) := by
  refine ite_eq_left ?_
  rw [Packet.ok, abs_le] at hz
  exact ⟨by unfold limit; linarith, by unfold limit; linarith⟩

theorem mesh_equal (hm : 0 < m) (z w : K.Z)
    (h : π z.2 = π w.2) (ht : Together (pins m) z.1.toAdd w.1.toAdd) :
    (mesh m π).tag z = (mesh m π).tag w := by
  have eq : z.1.toAdd ∈ strip m ↔ w.1.toAdd ∈ strip m := by
    simp only [strip, Set.mem_Ioc, ← not_le]
    rw [ht (-(limit m)) (by simp [pins]), ht (limit m) (by simp [pins])]
  have b := snap_eq hm (fun c hc => ht c (by simp [pins,hc]))
  simp only [mesh, eq, b, h]

theorem step_label (p : Nat.Primes) (k : K.G) (z : K.Z) :
    ∃ φ, IsConj (π (K.frob p)) φ ∧
      ∀ j, π (step K p k z j).2 = π z.2 * φ ^ j := by
  refine ⟨π (k * K.frob p * k⁻¹), π.toMonoidHom.map_isConj ?_, ?_⟩
  · exact isConj_iff.mpr ⟨k,rfl⟩
  · simp [step, Sky.disp]

section Mine

variable (P : Seed) {S : Static} (F : Surface K S) (C : Climate S)
variable (p : K.G →ₜ* P.G m)

@[instance_reducible] def mine : Station P where
  m := m
  g := ⟨K,S,F,mesh m p⟩
  c := C
  stamp a := stamp a.1
  code a := a.2

theorem fit (hm : 0 < m) (hs : F.Sound)
    (hn : (Geo.mk K S F (mesh m p)).Nesting) (hv : C.Valid)
    (hg : ∀ q ∈ P.sig.good, K.good q)
    (hf : ∀ q ∈ P.sig.good, IsConj (P.step m q) (p (K.frob q))) :
    (mine m P F C p).Fit where
  sound := hs
  nesting := hn
  valid := hv
  good := hg
  ok _ := stamp_ok hm _
  stamp z hz := by
    change |stamp ((mesh m p).tag z).1 - z.1.toAdd| ≤ (m:ℝ)⁻¹
    rw [tag m p z hz]
    have ⟨g,k⟩ := snap_near hm hz
    rw [abs_of_nonneg (sub_nonneg.mpr g)]
    linarith
  code {q} hq z k hz := by
    obtain ⟨φ, hφ, step⟩ := step_label p q k z
    refine ⟨φ, (hf q hq).trans hφ, fun j hj => ?_⟩
    change ((mesh m p).tag (Pitch.step K q k z j)).2 = ((mesh m p).tag z).2 * φ ^ j
    rw [tag m p (Pitch.step K q k z j) hj, tag m p z hz]
    exact step j

theorem mined [PeriodRings] (R : P.Registry) (d e : ℝ)
    (hm : 0 < m) (hs : F.Sound)
    (hn : (Geo.mk K S F (mesh m p)).Nesting) (hv : C.Valid)
    (hg : ∀ q ∈ P.sig.good, K.good q)
    (hf : ∀ q ∈ P.sig.good, IsConj (P.step m q) (p (K.frob q)))
    (hr : Rim.Law F C.mic R.rep ⊥ p d)
    (he : ∀ b : Box, (box K .low b).Regular ∧ (box K .low b).energy ≤ e * formatCost b)
    (hb : (mesh m p).Budget ⟨m⟩ ((m:ℝ)^255)) :
    Nonempty (Fuel R d e (mine m P F C p)) := by
  exact ⟨{
    fit := fit m P F C p hm hs hn hv hg hf
    budget := hb
    bin := Prod.fst
    π := p
    time _ := rfl
    label z hz := Prod.ext_iff.mp (tag m p z hz)
    rim := hr
    energy := he
  }⟩

end Mine
open Filter

def Supply [PeriodRings] {P : Seed} (R : P.Registry) (Q : Geo → Prop) :=
  ∃ d e : ℝ, 0 < d ∧ 0 < e ∧ ∀ᶠ m in atTop,
    ∃ v : Station P, v.m = m ∧ Q v.g ∧ Nonempty (Fuel R d e v)

end Boot
end OAI.NumberTheory.Langlands.GaloisReciprocity
