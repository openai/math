module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoltCouple
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Tower

/-!
# A film compatible with amplification

Right tensor actuation matched by specialization on every visible
ambient arrow and all ambient cuts. We check induced naturality for
all visible sleeve maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Reel

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}

structure Turbine (v : Reel e m p n) (w : ∀ i, (e i).Power)
    (E : ∀ i, (b i).N) (r : ℝ) where
  pos : 0 < r
  tendsto : Tendsto (fun i => (b i).rank (E i)) U.f (𝓝 r)
  F i : AF (D i).C (D i).C
  scales i : (F i).Scales ((b i).rank (E i))
  zip i X : IsoA (F i ((v.film i).v X)) ((v.film i).v (X ⊗ₒ E i))
  natural i {X Y} {a : (b i).Arr X Y} :
    (p.ink i).ok a →
    (F i).map ((v.film i).sp a) ≫ₐ (zip i Y).hom =
      (zip i X).hom ≫ₐ (v.film i).sp ((b i).A.wr a (E i))
  wash i {X} (s : Sb ((e i).eval X)) :
    (v.film i).wash _ ((w i).cyl (E i) s) =
      (zip i X).hom.push ((F i).sub ((v.film i).wash X s))

variable [Serre.Available.{0}]
variable {v : Reel e m p n} {w : ∀ i, (e i).Power} {E : ∀ i, (b i).N} {r : ℝ}
variable (t : Turbine v w E r)

namespace Turbine

@[instance_reducible]
def home : Verse m m := Verse.standard m m id tendsto_id
  (fun i => (w i).T.right (E i)) _ (fun i => (w i).scales _) _ t.pos _ t.tendsto
  (.of_forall fun _ => mul_comm ..)

@[instance_reducible]
def away : Verse n n := Verse.standard n n id tendsto_id
  t.F _ t.scales _ t.pos _ t.tendsto (.of_forall fun _ => mul_comm ..)

variable (x y : Sleeve e m)

abbrev bar (a : x.strip.Arr y.strip) :
    (x.bolt w E).strip.Arr (y.bolt w E).strip :=
  fun i => (b i).A.wr (a i) (E i)

def spin : IsoA (t.home.af x.strip.ambient) (x.bolt w E).strip.ambient :=
  m.plan.iso _ _ fun i => (w i).move _ _

theorem spin_edge (a : x.strip.Arr y.strip) :
    t.home.af.map (x.strip.edge _ a) ≫ₐ (t.spin y).hom =
      (t.spin x).hom ≫ₐ (x.bolt w E).strip.edge (y.bolt w E).strip (bar x y a) := by
  unfold Strip.edge
  rw [Verse.map]
  change _ ≫ₐ m.plan.map _ _ _ = m.plan.map _ _ _ ≫ₐ _
  erw [← ULPlan.map_seq, ← ULPlan.map_seq]
  apply ULPlan.map_congr
  intro i
  change ((w i).T.right _).map _ ≫ₐ _ =
    _ ≫ₐ (e i).map ((b i).A.wr _ _)
  rw [(e i).map_wr]
  exact (w i).wr_eq ((e i).map (a i)) _

theorem spin_sq : ((t.home.exact.sq x.strip.q).Square (x.bolt w E).strip.q
      (t.spin x).hom (aid _)) ∧
    (x.bolt w E).strip.q.Square (t.home.exact.sq x.strip.q)
      (t.spin x).inv (aid _) := by
  unfold Strip.q
  rw [Verse.sq]
  constructor
  · rw [← m.plan.map_aid]
    apply m.plan.sq_square
    intro i
    rw [Sleeve.bolt_strip]
    intro _ _ h
    erw [Mount.bolt_has, Mor.aid_apply, ← Mor.seq_apply,
      IsoA.hom_inv, Mor.aid_apply]
    exact h
  · rw [← m.plan.map_aid]
    apply m.plan.sq_square
    intro i
    rw [Sleeve.bolt_strip]
    intro _ _ h
    erw [Mor.aid_apply]
    exact (Mount.bolt_has (w i) (E i) (x.strip i)).mp h

theorem fits {a : x.strip.Arr y.strip} {f} (h : x.strip.Fits _ a f) :
    (x.bolt w E).strip.Fits (y.bolt w E).strip (bar x y a) (t.home.af.map f) := by
  have q := (t.spin_sq x).2.seq ((t.home.exact.square h).seq (t.spin_sq y).1)
  erw [spin_edge, IsoA.inv_hom_seq, Mor.seq_aid, Mor.aid_seq] at q
  exact q

theorem visible {f} (hf : x.strip.Visible p y.strip f) :
    (x.bolt w E).strip.Visible p (y.bolt w E).strip (t.home.af.map f) := by
  obtain ⟨_,a,h⟩ := hf
  exact ⟨_,fun i => (p.ink i).wr (a i) _,t.fits _ _ h⟩

theorem sends {f g} (h : x.Sends y f g) :
    (x.bolt w E).Sends (y.bolt w E) (Sleeve.Bolted w E x y f) (t.home.af.map g) := by
  have z := t.home.exact.square h
  unfold Sleeve.window Sleeve.total at z
  rw [Verse.sq,Verse.sq,Verse.map] at z
  exact z

def zap : IsoA (t.away.af (v.ambient x.strip)) (v.ambient (x.bolt w E).strip) :=
  n.plan.iso _ _ fun i => t.zip i _

theorem zap_edge {a} (k : x.strip.Good p y.strip a) :
    t.away.af.map (v.edge _ _ a) ≫ₐ (t.zap y).hom =
      (t.zap x).hom ≫ₐ v.edge (x.bolt w E).strip (y.bolt w E).strip (bar x y a) := by
  unfold Reel.edge
  rw [Verse.map]
  change _ ≫ₐ n.plan.map _ _ _ = n.plan.map _ _ _ ≫ₐ _
  erw [← ULPlan.map_seq, ← ULPlan.map_seq]
  exact ULPlan.map_congr _ _ _ fun i => t.natural i (k i)

lemma q_lo (x) :
    (v.q x).lo = n.plan.sub _ (fun i => (v.film i).wash _ (x i).q.lo) := by
  unfold Reel.q Bulk.Rinse.Chart.away
  erw [ULPlan.sq_lo]
  exact ULPlan.sub_congr _ _ fun i => ((v.plate x).paints i).lo.symm

theorem zap_lo :
    (t.zap x).hom.push (t.away.exact.sq (v.q x.strip)).lo =
      (v.q (x.bolt w E).strip).lo := by
  rw [AF.Exact.sq_lo, q_lo, q_lo,Verse.sub]
  change (n.plan.map _ _ _).push _ = _
  erw [← ULPlan.sub_push]
  apply ULPlan.sub_congr
  intro i
  rw [Sleeve.bolt_strip,Mount.bolt_lo]
  exact (t.wash i (x.strip i).q.lo).symm

lemma q_hi (x) :
    (v.q x).hi = n.plan.sub _ (fun i => (v.film i).wash _ (x i).q.hi) := by
  unfold Reel.q Bulk.Rinse.Chart.away
  erw [ULPlan.sq_hi]
  exact ULPlan.sub_congr _ _ fun i => ((v.plate x).paints i).hi.symm

theorem zap_hi :
    (t.zap x).hom.push (t.away.exact.sq (v.q x.strip)).hi =
      (v.q (x.bolt w E).strip).hi := by
  rw [AF.Exact.sq_hi, q_hi, q_hi,Verse.sub]
  change (n.plan.map _ _ _).push _ = _
  erw [← ULPlan.sub_push]
  apply ULPlan.sub_congr
  intro i
  rw [Sleeve.bolt_strip,Mount.bolt_hi]
  exact (t.wash i (x.strip i).q.hi).symm

def jump : IsoA (t.away.af (v.read x.strip)) (v.read (x.bolt w E).strip) :=
  Sq.iso _ _ _ (t.zap_lo x) (t.zap_hi x)

theorem jump_sq :
    (t.away.exact.sq (v.q x.strip)).Square (v.q (x.bolt w E).strip)
      (t.zap x).hom (t.jump x).hom := Sq.square_iso ..

theorem jump_map {f} (hf : x.strip.Visible p y.strip f) :
    t.away.af.map (v.map x.strip y.strip f) ≫ₐ (t.jump y).hom =
      (t.jump x).hom ≫ₐ v.map (x.bolt w E).strip (y.bolt w E).strip (t.home.af.map f) := by
  obtain ⟨_,a,h⟩ := hf
  apply ((t.away.exact.square (v.map_square a h)).seq (t.jump_sq y)).unique
  rw [t.zap_edge _ _ a]
  exact (t.jump_sq x).seq
    (v.map_square (fun i => (p.ink i).wr (a i) _) (t.fits _ _ h))

end Turbine
end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Reel
