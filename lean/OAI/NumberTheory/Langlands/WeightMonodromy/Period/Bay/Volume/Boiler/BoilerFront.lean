module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume.BoilerStove
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows.ThermalChord
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Nozzle.Front.NozzleTest
public import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.EN.Socket.View

/-!
# Chord coordinates

Realize Nozzle.Front at width h; identify poles of width t≤h with loci.
Read actor entries using coordinates; deduce fitting and Teich pitch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume
open _root_.Filter EN Arrows.Scene.Windows
open scoped Ac

variable {r : Run} {b : Bay r} {u : ℕ → PosReal}
  {K : LabelKit} {G : Geo K} [Env] [Control G] [Split G] {A : ALab K}
  {S : Socket G} {wire : S.plan.Wire A} {v : b.Volume u}

namespace Boiler

variable (B : v.Boiler S wire)

local notation "Mat" => Matrix r.C.I r.C.I v.R

local notation "page" h:arg => El (S.W.eval h (S.box wire))

def front (h : ℝ) : Nozzle.Front r.C v.R (page h) where
  pre t := let u := S.W.chord h (S.box wire) t
           { carrier := {x | x ∈ u}
             add_mem' := u.add_mem
             zero_mem' := u.zero_mem
             neg_mem' := u.neg_mem }
  mono := fun _ _ e => S.W.chord_mono _ _ e
  act :=
    { toFun := fun p => (B.cast h p).addHom
      map_zero' := by rw [map_zero]; ext; exact Mor.zero_apply ..
      map_one' := by rw [map_one]; ext; exact Mor.aid_apply ..
      map_add' := by intro _ _; rw [map_add]; ext; exact Mor.add_apply ..
      map_mul' := by intro _ _; rw [map_mul]; ext; exact Mor.mul_apply .. }
  stable p {s} {_} h' := S.W.chord_sends (B.look p) s _ h'

variable {h : ℝ}

def patch (h : ℝ) (p : Mat) (t) :=
  (B.cast h p).push (S.W.chord h (S.box wire) t)

lemma mem_patch {p : Mat} (hp : IsIdempotentElem p) (t) (x : page h) :
    x ∈ B.patch h p t ↔ (B.front h).Locus p t x := by
  have hi : (B.cast h p).Idem := hp.map (B.cast h)
  rw [patch, hi.push_eq (S.W.chord_sends (B.look p) ..), Sb.mem_inf, hi.mem_range]
  rfl

lemma via_patch (p : Mat) {t} (le : t ≤ h) :
    B.pole p t = S.view h wire (B.patch h p t) := by
  change S.view t wire _ = S.view h wire (((S.W.eval h).map (B.look p)).push _)
  rw [S.W.push_chord _ le, S.view_drop wire (.rise le), neg_zero, shift_zero,
    sup_eq_left.mpr (S.view_nonneg ..)]
  rfl

abbrev cell (h) : v.R →+* Mor (S.W.eval h B.axis) (S.W.eval h B.axis) :=
  ((S.W.eval h).endHom B.axis).comp (B.scalar.comp v.binder.ink.post.proj)

abbrev peek (h i) := (S.W.eval h).map (B.proj i)

abbrev put (h i) := (S.W.eval h).map (B.incl i)

lemma rebuild (x : page h) :
    ∑ i, B.put h i (B.peek h i x) = x := by
  have e := congrArg (fun p => ((S.W.eval h).map p) x) B.total
  simpa using e

lemma peek_ext (x y : page h) (e : ∀ i, B.peek h i x = B.peek h i y) : x = y := by
  rw [← B.rebuild x, ← B.rebuild y]
  simp only [e]

lemma peek_pre (x : page h) (t) :
    x ∈ (B.front h).pre t ↔ ∀ i, B.peek h i x ∈ S.W.chord h B.axis t := by
  constructor
  · exact fun h i => S.W.chord_sends (B.proj i) _ _ h
  · intro hx
    rw [← B.rebuild x]
    exact AddSubgroup.sum_mem _ fun i _ => S.W.chord_sends (B.incl i) _ _ (hx i)

lemma peek_act (x : page h) (p : Mat) (j) :
    B.peek h j ((B.front h).act p x) = ∑ i, B.cell h (p j i) (B.peek h i x) := by
  change B.peek h j (B.cast h p x) = _
  nth_rw 1 [← B.rebuild x]
  rw [Mor.map_sum, Mor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (fun m => ((S.W.eval h).map m) (B.peek h i x)) (B.entry (v.wipe p) i j)
  simpa using e

lemma peek_diag (x : page h) (z : v.R) (i) :
    B.peek h i ((B.front h).act (Matrix.scalar _ z) x) = B.cell h z (B.peek h i x) := by
  rw [B.peek_act,Finset.sum_eq_single i]
  · simp
  · intro j _ e
    simp [Matrix.scalar, e.symm]
  · simp

lemma cell_stripe (z : r.Stripe) (h) : B.cell h (v.binder.stripe z) =
    (S.W.eval h).map (B.scalar (v.binder.stripe z)) :=
  congrArg (fun z => (S.W.eval h).map (B.scalar z)) (v.binder.proj_stripe z)

open Nozzle PageMatrix

lemma fits (hh : 1 ≤ h)
    (P : Matrix r.C.Tags r.C.Tags r.Stripe) (Q : Matrix r.C.Tags r.C.Tags v.R)
    (hr : ∀ i j, ∃ d, Run.Stripe.Nil r (r.fuel b.W₁ u) d ∧
      v.binder.stripe (P i j) - Q i j = v.binder.stripe d) :
    (B.front h).Fits (P.map v.binder.stripe) Q := by
  let p := stencilProj r.C (P.map v.binder.stripe)
  let q := stencilProj r.C Q
  have e : p.map (B.cell 1) = q.map (B.cell 1) := by
    unfold p q stencilProj
    rw [Matrix.map_add, Matrix.map_add, map_paste, map_paste]
    congr 2
    ext i j : 1
    obtain ⟨d,nd,eq⟩ := hr i j
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, eq,
      B.cell_stripe]
    exact B.nil nd
    all_goals exact map_add _
  have hz : (S.W.eval 1).map (B.look (p-q)) = 0 := by
    change B.cast 1 (p-q) = 0
    rw [map_sub,sub_eq_zero]
    apply Mor.ext; intro x
    apply B.peek_ext
    intro i
    change B.peek _ i ((B.front _).act p x) = B.peek _ i ((B.front _).act q x)
    rw [peek_act,peek_act]
    simpa only [Matrix.map_apply] using congrArg (fun m => ∑ j, m i j (B.peek 1 j x)) e
  intro x hx
  have e' := Mor.mem_ker.mp (S.W.chord_nil _ hh hz hx)
  change (B.cast h (p-q)) x = 0 at e'
  rw [map_sub,Mor.sub_apply,sub_eq_zero] at e'
  exact e'

omit [Env] in
private lemma zone_scalar (z : v.R) :
    box r.C.auxIn (Matrix.scalar _ z) = Matrix.scalar _ z * zone r.C.auxIn := by
  rw [box_eq,zone,← Matrix.mul_assoc]
  congr 1
  ext i j
  simp [Matrix.scalar,PageMatrix.inc]
  rw [Matrix.one_apply]
  split <;> simp

lemma pitch (hh : 1 ≤ h) {k : ℝ} (hk : 0 ≤ k) (le : k ≤ 1)
    {z : r.Stripe} (hz : Run.Stripe.Teich r (r.fuel b.W₁ u) k z) :
    (B.front h).Pitch (Matrix.scalar _ (v.binder.stripe z)) k := by
  intro x hx
  rw [zone_scalar,(B.front _).act_mul,hx.2]
  constructor
  · rw [B.peek_pre]
    intro i
    rw [peek_diag,B.cell_stripe, ← S.W.tone_chord _ (B.teich hk hz) hk le hh]
    exact Mor.mem_push.mpr ⟨_, (B.peek_pre x 1).mp hx.1 i,rfl⟩
  rw [B.peek_pre]
  rw [S.W.tone_ker _ (B.teich hk hz) hk (le.trans hh)]
  constructor
  · intro e i
    rw [Mor.mem_ker, ← B.cell_stripe, ← B.peek_diag, e, Mor.map_zero]
  · intro hx
    apply B.peek_ext
    intro i
    rw [B.peek_diag, B.cell_stripe, Mor.map_zero]
    exact Mor.mem_ker.mp (hx i)

end Boiler
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume
