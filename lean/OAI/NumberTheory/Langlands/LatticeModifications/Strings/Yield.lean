module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Rehearse
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Chase
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tickets
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Yield
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Heat

/-!
# Pricing from rentals

Use staircase attack (Chase), song and mixer attempts (Rehearse),
and the generic Kiln yield machinery. Similar to Kiln.Heat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Kiln Dust Mirror Supply Palet
open Filter Topology
open scoped Ac

def mist (J : Finset Badges) (M : ℕ) : Rack.Fog where
  sent := (M : ℝ) + 2
  cp := meter M J.card
  cq := stride M * meter M J.card

section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  [TauDepth C] [SemTensor C] [ProfileTensor C]
  {G : Gadget N C} {J : Finset Badges} {X Y Z E : N}
  {V W : Pair J → N} {R : Rack J E X V W} {s : Stair G Badges X}
  {a : ∀ i, Band G (V i)} {b : ∀ i, Shutter G Badges (W i)}
  {M : ℕ} {e : ℝ}

lemma Exam.thins (t : Exam s R a b M e) (ep : 0 ≤ e) :
    R.Win (s.rail J) a (fun i => (b i).toScreen) (mist J M) e := by
  intro _ _ _ _ hp hq top
  rw [s.last] at top
  refine ⟨t.sends ep hp hq, fun low => ?_⟩
  obtain ⟨left, right⟩ := t.win ep ⟨hp, hq, fun i _ => low i⟩ top
  refine ⟨left, fun i => ?_⟩
  simp only [mist, mul_assoc]
  exact right i

lemma Tickets.buy {z : Shutter G Badges Z} {j r} {f : Mor (X ⊗ₒ Y) Z}
    (t : Tickets G s z J j r f e) :
    ∃ x : Option (Fin r) → Spigot Y,
      (∀ k, G.rank (x k).carrier = 1) ∧ ∀ k, Strike s z J j (key k) (plug (x k).val f) e := by
  have bound (k : Option (Fin r)) : key k ≤ (r : ℕ) := by
    cases k with
    | none => exact Nat.zero_le _
    | some k => exact k.isLt
  choose x w h using fun k => t _ (bound k)
  exact ⟨x,w,h⟩

lemma Stair.last_level (s : Stair G Badges X) (J) :
    (s.rail J).lastBand J.card = s.level J := by
  simp [Rail.lastBand, Stair.level, Stair.rail]
  rintro rfl; exact s.blank.symm

end

variable {A : Gear} {m : Mill A.N Badge} {B : Badges} {c : Cell Badge} {t : Tuning}

/-- Input for invoking the contests. -/
structure Prepaid (A : Gear) (m : Mill A.N Badge)
    (B : Badges) (c : Cell Badge) (t : Tuning) : Prop where
  onGear : A.On
  valid : m.Valid B
  light : m.Light A.c.rank B
  sub : c.G ⊆ B.powerset
  ready : StringsReady A m t c.G

def maxArity (c : Cell Badge) (t : Tuning) : ℕ :=
  c.G.sup fun j => (t.arity j : ℕ)

lemma arity_le (c : Cell Badge) (t : Tuning) :
    ∀ j ∈ c.G, (t.arity j : ℕ) ≤ maxArity c t :=
  fun _ h => Finset.le_sup (f := fun j => (t.arity j : ℕ)) h

/-- Choose tolerable rental error. -/
structure LowMist (J : Finset Badges) (c : Cell Badge) (t : Tuning) (x δ ε : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  gains : x - ε ≤ winsRate J (mist J (maxArity c t)) δ x

lemma lowMist (J : Finset Badges) (c : Cell Badge) (t : Tuning) (x : ℝ) {ε} (pos : 0 < ε) :
    ∃ δ, LowMist J c t x δ ε := by
  have k : Continuous (fun d => winsRate J (mist J (maxArity c t)) d x) := by
    unfold winsRate
    fun_prop
  have near : ∀ᶠ d in 𝓝[>] 0, x - ε < winsRate J (mist J (maxArity c t)) d x :=
    (k.tendsto 0).mono_left nhdsWithin_le_nhds (lt_mem_nhds (by simpa [winsRate]))
  obtain ⟨d,le,small,p⟩ := (near.and ((eventually_lt_nhds zero_lt_one |>.filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  exact ⟨d,p,small.le,le.le⟩

variable [BoardKit] [SemiRotorKit.{0,0}] {P : Curve} {a u h δ ε : ℝ}

lemma Rime.chilled {H : A.c.Cut (m.b.v c.A)}
    (w : Rime A.g m.b P c a t u h δ H)
    (fit : Prepaid A m B c t) (low : LowMist c.G c t (cold P c.G a t) δ ε)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hw : h ≤ A.g.W) :
    Chilled A m P c a t u h ε H := by
  obtain ⟨s,l,hs,hl,hsl,r,_,hr,hr',jobs⟩ := w
  choose z roll tk using fun j : c.G => jobs j.val j.prop
  choose x wt strike using fun j => (tk j).buy
  obtain ⟨n,tryout⟩ := attempt fit.onGear fit.valid fit.light fit.sub fit.ready x wt
  let dummy (_ : Pair c.G) : Band A.g (m.b.v c.A) := ⟨⊥,⊥,le_rfl⟩
  have ep := mul_nonneg low.pos.le (mul_nonneg hl.le hu)
  have test : Exam r ((iceFork m c).rack n) dummy
      (fun i => z (idx i)) (maxArity c t) (δ*(l*u)) :=
    tryout.ice (arity_le c t) (fun i => strike (idx i)) (fun _ => rfl) ep
  have dn (i) : l*u*(0-δ) ≤ (dummy i).span := by
    simpa [dummy, Band.span] using mul_nonneg (mul_nonneg hl.le hu) low.pos.le
  apply (mul_le_mul_of_nonneg_left low.gains (mul_nonneg hh hu)).trans
  apply le_trans _ (iceFork_le A.g m c H h)
  apply le_trans _ (tryout.price (valid_iceFork m c) H h)
  rw [← Stair.last_level] at hr'
  simpa [bits, cold] using (test.thins ep).warms (D := fun _ => 0) tryout.one
    hr hr' dn (fun i => roll (idx i)) hs hl hsl low.small hh hw

lemma Glaze.glazed {X v e tol}
    (w : Glaze A.g m.b P c X a t u h δ v e tol)
    (fit : Prepaid A m B c t) (low : LowMist c.G c t (cold P c.G a t) δ ε)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hw : h ≤ A.g.W) :
    Glazed A m P c X a t u h ε v e tol := by
  obtain ⟨H,s,r,g⟩ := w
  exact ⟨H,s,r.chilled fit low hu hh hw,g⟩

lemma Lava.heated {y : c.G}
    (w : Lava A.g m.b P c y a t u δ)
    (fit : Prepaid A m B c t)
    (low : LowMist (c.G.erase y.val) c t (hot P (c.G.erase y.val) a t (t.width y)) δ ε)
    (hu : 0 ≤ u) :
    Heated A m P c y a t u ε := by
  let J := c.G.erase y.val
  obtain ⟨s,l,hs,hl,hsl,r,p,_,hr,hr',hp,jobs⟩ := w
  choose z d roll tk wide side using fun j : J => jobs j.val j.prop
  choose v wt strike using fun j => (tk j).buy
  obtain ⟨x,wgt,xy,xj⟩ :=
    patchErase (p := fun j (w : Option (Fin (t.arity j)) → Spigot (m.b.v j)) =>
      ∀ k, A.c.rank (w k).carrier = 1) y (fun _ => p) (fun _ => hp) v wt
  obtain ⟨n,tryout⟩ := attempt fit.onGear fit.valid fit.light fit.sub fit.ready x wgt
  have ep := mul_nonneg low.pos.le (mul_nonneg hl.le hu)
  have test : Exam r ((coalFork m c y).rack n) (fun i => d (idx i))
      (fun i => z (idx i)) (maxArity c t) (δ*(l*u)) := by
    refine tryout.coal (arity_le c t) y (fun i => ?_) (fun i => ?_)
    · have e : x (other y i) = v (idx i) := xj (idx i)
      rw [e]
      exact strike (idx i)
    · rw [xy]; exact side (idx i)
  apply (mul_le_mul_of_nonneg_left low.gains (mul_nonneg A.c.pos.le hu)).trans
  apply le_trans _ (coalFork_le A.g m c y)
  apply le_trans _ (tryout.price (valid_coalFork m c y) ⊤ _)
  refine (test.thins ep).warms (D := fun i => P (a+t.width i.j)) tryout.one hr ?_
    (fun i => wide (idx i)) (fun i => roll (idx i)) hs hl hsl low.small A.c.pos.le le_rfl
  rw [Stair.last_level, Band.spanUnder, inf_top_eq, sup_eq_left.mpr (r.level _).le,
    sub_sub_eq_add_sub, add_sub_right_comm]
  exact hr'

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
