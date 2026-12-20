module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Shelf
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)

section

variable (q)

@[simp] lemma slot_ga (x hx) : (slot q x hx).ga = hereG q x := rfl
@[simp] lemma slot_base (x hx) : (slot q x hx).base = 1 := rfl

@[simp] lemma tab_ga (k hk) : (tab q k hk).ga = hereK q k := rfl
@[simp] lemma tab_base (k hk) : (tab q k hk).base = 1 := rfl

@[simp] lemma tie_ga (t ht k e) : (tie q t ht k e).ga = hereK q k := rfl
@[simp] lemma tie_base (t ht k e) : (tie q t ht k e).base = loc q t := rfl

@[simp] lemma bow_ga (t ht) : (bow q t ht).ga = hereK q (mirror q t) := rfl
@[simp] lemma bow_base (t ht) : (bow q t ht).base = loc q t := rfl

@[simp] lemma skid_ga : (skid q).ga = (hereG q (diagA (uniformizer q)))⁻¹ := rfl
@[simp] lemma skid_base : (skid q).base = loc q (glide q) := rfl

@[simp] lemma tab_one : tab q 1 (map_one _) = 1 := Duo.ext (map_one _) rfl

end

lemma mem_invisible :
    w ∈ invisible q R ↔ ∀ k (e : k.det = 1), tab q k e • w ∈ R := Iff.rfl

lemma mem_ice :
    w ∈ ice q R C ↔ w ∈ C ∧ w ∈ invisible q R := Iff.rfl

namespace Anchored

variable (a : Anchored q J)
include a

lemma plain (hw : w ∈ J) {g : Link} (e : g.base = 1) : g • w ∈ J :=
  a g ⟨1, by simp [e]⟩ w hw

lemma slot_mem (hw : w ∈ J) (x hx) : slot q x hx • w ∈ J := a.plain hw rfl

lemma tab_mem (hw : w ∈ J) (k hk) : tab q k hk • w ∈ J := a.plain hw rfl

lemma bow_mem (hw : w ∈ J) (t ht) : bow q t ht • w ∈ J :=
  a _ ⟨t, rfl⟩ w hw

lemma skid_mem (hw : w ∈ J) : skid q • w ∈ J :=
  a _ ⟨glide q, rfl⟩ w hw

end Anchored

namespace Held

lemma top (hw : Held q ⊤ w) (k hk) : tab q k hk • w = w :=
  hw k hk (Subgroup.mem_top _)

lemma sub {U v} (hv : Held q U v) (hw : Held q U w) : Held q U (v-w) :=
  fun k e hk => by rw [smul_sub, hv k e hk, hw k e hk]

lemma invisible_of (hw : Held q ⊤ w) (hr : w ∈ R) : w ∈ invisible q R :=
  mem_invisible.mpr fun _ _ => by rwa [hw.top]

lemma move (hw : Held q ⊤ w) {a : Link} (ha : evG q a.ga ∈ integral q) :
    Held q ⊤ (a • w) := by
  obtain ⟨k, hk⟩ := ha
  intro s hs _
  let l := k⁻¹ * (s * k)
  have hl : l.det = 1 := by simp [l, hs]
  have e : a⁻¹ * (tab q s hs * a) = tab q l hl := by
    refine Duo.ext ?_ (by simp)
    have z := conjugate_hereG q a.ga⁻¹ (kin q s)
    simpa [l, mul_assoc, ← hk] using z
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, mul_assoc, e, hw.top]

end Held

namespace Shelf

include h

/-- Invisible vectors give zero residue even after arbitrary links above q. -/
lemma covered (a : Link) (t) (e : a.base = loc q t)
    (hw : w ∈ invisible q R) :
    a • w ∈ R := by
  obtain ⟨k, hk, line⟩ := kin_cover (evG q a.ga)⁻¹
  let u := tab q k⁻¹ (by simp [hk])
  have z : (evG q (a * u⁻¹).ga).c = 0 := by
    simpa [Agree, u] using Agree.symm line
  have s := h.residue (a * u⁻¹) t (by simp [u, e]) z
    (u • w) (mem_invisible.mp hw _ _)
  rwa [mul_smul, inv_smul_smul] at s

lemma covered_anchor : Anchored q (invisible q R) := by
  rintro a ⟨t,e⟩ w hw
  refine mem_invisible.mpr fun k hk => ?_
  rw [← mul_smul]
  exact h.covered _ t (by simp [e]) hw

lemma ice_anchor : Anchored q (ice q R C) :=
  fun a e w hw => ⟨h.anchor a e w hw.1, h.covered_anchor a e w hw.2⟩
