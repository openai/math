module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Diapason

/-!
# Scalar root groups for a gear axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

open Classical

structure Axis (a : l.Rig) where
  d : Bool
  r : (std S.n d).Root
  e : S.Emb

namespace Axis

variable (b : Axis a)

def key : a.Key := .inl ⟨b.d,b.r,b.e⟩
abbrev w := a.width b.key
abbrev Band := std S.n b.d

def coeff (j : S.Emb) : WI p := noteK p (l.gearMatrix j b.e)

lemma cog_width (j) (h : b.coeff j ≠ 0) :
    a.mu b.d j b.r.i = b.w + a.mu b.d j b.r.j := by
  have cy : l.perm.SameCycle j b.e := by
    by_contra hc
    exact h (by rw [coeff,l.gearMatrix_zero _ _ hc,map_zero])
  have cp : a.copies j = a.copies b.e := by
    obtain ⟨i,hi⟩ := cy.symm.exists_nat_pow_eq
    rw [← hi]; clear hi
    induction i with
    | zero => simp
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,a.invariant,ih]
  have ge := a.mu_lt b.d b.r b.e
  rw [w,key,width, Int.toNat_of_nonneg (sub_nonneg.mpr ge.le)]
  simp only [mu_apply,cp,sub_add_cancel]

def flick (x : WI p) : b.Band.Strip S.Emb (WI p) :=
  Strip.single b.r fun j => b.coeff j * x

def pip (x : WR p) : S.MG (WR p) :=
  (Strip.single b.r fun j => embed p (b.coeff j) * x).u

lemma pip_embed (x) :
    b.pip (embed p x) = Gauge.map (embed p) (b.flick x).u := by
  simp [pip,flick,Strip.u_along, Strip.single_along,Function.comp_def]

lemma pip_add (x y) : b.pip (x+y) = b.pip x * b.pip y := by
  rw [pip,pip,pip, ← Strip.u_single_add]
  simp_rw [mul_add]; rfl

lemma pip_cut {t x y} (e : cut p t x = cut p t y) :
    Congr (dep p t) (b.pip x) (b.pip y) := by
  change Gauge.map (cut p t) _ = Gauge.map (cut p t) _
  simp [pip,Strip.u_along,Strip.single_along,Function.comp_def,e]

lemma strike_pip (u x) :
    strike p (a.mu b.d) u * b.pip x =
    b.pip (x * u.val^b.w) * strike p (a.mu b.d) u := by
  apply Strip.dg_mul_u
  intro r j
  unfold Strip.single powv
  split
  · subst r
    by_cases h : b.coeff j = 0
    · simp [h]
    · rw [b.cog_width j h,zpow_add,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val]
      ring
  · simp

lemma accent (k n) :
    b.pip n * c.keyFrame k b.d =
    c.keyFrame k b.d * b.pip (n * (c.keyUnit k b.d).val ^ b.w) := by
  unfold keyFrame
  rw [map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, ← strike_pip, inv_mul_cancel_left]


def impulse {A} [Zero A] (x : A) (i : Cog S b.d) : A :=
  if i = (b.r,b.e) then x else 0

lemma impulse_gear (x) :
    l.gear (noteK p) (b.impulse x) = b.flick x := by
  funext r j
  by_cases h : b.r = r
  · subst r
    simp [impulse,flick,coeff,gear,Strip.single]
  · simp [impulse,flick,gear,h,Ne.symm h,Strip.single]

def agent (n : ℕ) : l.J := l.cogJ (b.impulse n)

lemma agent_unit (n) : b.agent n ∈ J.unit _ _ _ _ := l.cogJ_unit _

lemma agent_gauge (n) : l.field.gauge (b.agent n) = b.pip n := by
  rw [agent,voice_cogJ,show (n:WR p) = embed p n from (map_natCast ..).symm,
    pip_embed, ← impulse_gear]
  apply congrArg (fun x => Gauge.map (embed p) (l.gear (noteK p) x).u)
  funext i
  simp [impulse]

abbrev shade (x) := a.paint (spot b.key x)

lemma shade_key {t x} (hx : x ∈ safe p t) : ∀ i, b.shade x i ∈ safe p t := by
  apply tinct_mem
  intro k; unfold spot; split
  · exact hx
  · exact zero_mem _

lemma run_key (N x) :
    Gauge.map (embed p) ((a.run N (b.shade x)).P b.d) = b.pip (embed p x) := by
  rw [pip_embed,run_P,shade,paint,leg_tinct, ← impulse_gear]
  apply congrArg (fun x => Gauge.map (embed p) (l.gear (noteK p) x).u)
  funext k
  simp [spot,key,impulse]

lemma run_off (N x) :
    (a.run N (b.shade x)).P (!b.d) = 1 := by
  have e : (fun k => spot b.key x (.inl ⟨!b.d,k⟩)) = 0 := by
    funext k
    simp [spot,key]
  rw [run_P,shade,paint,leg_tinct,e,gear_zero,Strip.u_zero]

lemma run_capo (N x j) :
    (a.run N (b.shade x)).aux j = a.capo N _ j := by
  have e : a.aux (spot b.key x) j = 0 := by
    funext r; simp [spot,key,aux]
  rw [run_aux,shade,paint,aux_tinct,e,Step.upper_zero,mul_one]

end Axis

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
