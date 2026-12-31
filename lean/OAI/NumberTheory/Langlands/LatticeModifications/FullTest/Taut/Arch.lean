module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut.Cushion
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-!
# Paired unit inserts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Taut

open PIT _root_.CategoryTheory DG Program Upper Supply Emission Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m n : T.Records}

local notation "M" => x.edict m U F
local notation "N" => x.edict n U F

variable {p q r : Sheet (x.machine m).N Idle}
variable {pm : (x.edict m U F).program.ok p} {pn : (x.edict n U F).program.ok p}
variable {qm : (x.edict m U F).program.ok q} {qn : (x.edict n U F).program.ok q}
variable {rm : (x.edict m U F).program.ok r} {rn : (x.edict n U F).program.ok r}

variable (k : Orbit x U F m n)
private lemma gold {f g}
    (a : (M).program.Go false p q f) (b : (N).program.Go false p q g)
    (v : Gold (M) ⟨_,pm⟩ ⟨_,qm⟩ f) (w : Gold (N) ⟨_,pn⟩ ⟨_,qn⟩ g)
    (t : ∀ᶠ i in U.f, (f.val i ()).Twin (g.val i ())) :
    Drawn pm qm pn qn := ⟨_,_,a,b,t,v,w⟩

include k

private lemma trans (a : Drawn pm qm pn qn) (b : Drawn qm rm qn rn) : Drawn pm rm pn rn := by
  obtain ⟨f,g,A,B,t,_,_⟩ := a
  obtain ⟨f',g',A',B',u,_,_⟩ := b
  refine ⟨_,_,Go.seq qm A A',Go.seq qn B B',?_,?_,?_⟩
  · filter_upwards [k.cover,t,u,pm.toClear.holds,qm.toClear.holds,rm.toClear.holds]
      with _ z i j x y w using i.seq j z x y w
  · rw [← arrow_comp _ (q := ⟨_,qm⟩) A A',Functor.map_comp]
    infer_instance
  · rw [← arrow_comp _ (q := ⟨_,qn⟩) B B',Functor.map_comp]
    infer_instance

private lemma refl : Drawn pm pm pn pn := by
  refine ⟨_,_,Go.id _,Go.id _,?_,?_,?_⟩
  · filter_upwards [k.cover,pm.toClear.holds] with _ z i using Mat.Twin.id _ z i
  all_goals
    rw [arrow_id]
    infer_instance

private abbrev dry (pm : (M).program.ok p) := sym (Edict.unit_compatible
  (⟨_,pm⟩ : (M).Packet))

private lemma dry_draw (bm : (M).Basic) (bn : (N).Basic) :
    Drawn pm (pair (dry pm)).ok pn (pair (dry pn)).ok := by
  refine ⟨_,_,(Loom.right bm.good _).2,(Loom.right bn.good _).2,?_,?_,?_⟩
  · filter_upwards [k.cover,pm.toClear.holds,(pair (dry pm)).ok.toClear.holds] with i c a b v w
    let e := (Rib.right p.box).val i
    change Car.Twin ((e.inv _ _).at v w) ((e.inv _ _).at v w)
    unfold PktPerm.inv
    by_cases h : e.reindex w = v
    · subst v
      rw [Mat.cols_same,Mat.cols_same]
      exact Car.Twin.ofEq _ c _ _
    · rw [Mat.cols_ne _ _ h,Mat.cols_ne _ _ h]
      exact Car.Twin.zero (c.obj ((b w).sub (a v)))
  · exact inferInstanceAs (IsIso ((M).program.test.gen.map (Edict.right bm ⟨_,pm⟩).inv))
  · exact inferInstanceAs (IsIso ((N).program.test.gen.map (Edict.right bn ⟨_,pn⟩).inv))

variable [Serre.Available.{0}] [RoofLaw]
variable (hm : Keeping (stand x U F m)) (hn : Keeping (stand x U F n))
variable (press : Littoral.Press (x.wharf n U F) (x.viewer n))
variable (pay : Waiver (stand x U F m))
include hm hn press pay

private lemma draw
    (a : Compatible (⟨_,pm⟩ : (M).Packet) ⟨_,qm⟩)
    (b : Compatible (⟨_,pn⟩ : (N).Packet) ⟨_,qn⟩)
    (hp : rk (⟨_,pn⟩ : (N).Packet) = 1) (hq : rk (⟨_,qn⟩ : (N).Packet) = 1)
    (z : q.tag = 0) (w : ∀ᶠ i in U.f, wt (⟨_,qn⟩ : (N).Packet) i = 1) :
    Drawn pm (pair a).ok pn (pair b).ok := by
  obtain ⟨g,h⟩ := cushion_unit hn press hq z w
  obtain ⟨f,v,t⟩ := carry k qm z pay h
  refine trans k (dry_draw k hm.ready.basic hn.ready.basic) ?_
  have i := after hm (dry pm) a hp hq z.symm v
  have j := after hn (dry pn) b hp hq z.symm h
  refine gold (Go.wl (M).unit.ok qm pm v.go) (Go.wl (N).unit.ok qn pn h.go) i j ?_
  filter_upwards [k.cover,t,(M).unit.ok.toClear.holds,qm.toClear.holds,pm.toClear.holds]
    with _ c d a b s using d.wl c a b s

private def Back (m : T.Records) (p q : (N).Packet) := ∀ pm qm, Drawn (x := x) (m := m) pm qm p.ok q.ok

omit k hm hn press pay [Serre.Available] [RoofLaw] in
private lemma small {q : (N).Packet} (pm : (M).program.ok p)
    (a : In (N).st (addr q) p.box.use) : (M).program.ok q.val := by
  have u := pm.usage.mono a
  exact ⟨⟨⟨(parcel q).approaches,u.toAllowed,(parcel q).term⟩,u,(parcel q).bound⟩,
    q.ok.admits⟩

open Grid Grid.Noon
variable {σ : Type} {d : σ → ℕ} {o : Entry I Idle} {θ : σ → ℚ →+ Entry I Idle}
  {A : Atlas (x.machine n) d} {R : σ → Region (x.machine n)}

private lemma back_list (w : A.Licit (N) o θ R)
    {p : (N).Packet} (g : p.val = ⟨A.origin,o⟩) (l : List σ) (nd : l.Nodup) :
    ∃ q : (N).Packet, q.val = ⟨A.boxList l 0,o⟩ ∧
      Back m p q ∧ rk q = 1 ∧
      ∀ c, c ∉ l → Away (N).st (A.axis c).whole (addr q) := by
  induction l with
  | nil =>
    refine ⟨p, g, (fun _ _ => refl k), by rw [rk,g]; exact w.rank, fun c _ => (Away.symm ?_)⟩
    rw [addr,g]
    exact w.fresh c
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨q,e,h,r,f⟩ := ih nd
    let u : Blade (N) (d a) := ⟨_,_,_,w.axis a,w.fee a⟩
    let y : (N).Packet := ⟨u.sheet 0,u.ok 0⟩
    have i : In (N).st (addr y) (A.axis a).whole := .of_forall (u.footprint 0)
    have t := compat.mpr ((f a out).symm.of i)
    have z : y.val.tag = 0 := map_zero (θ a)
    have one : rk y = 1 := u.rank_one 0
    refine ⟨pair t, ?_, ?_,
      by rw [rk_pair,r,one,mul_one],
      fun c hc => ?_⟩
    · change (⟨_,q.val.tag + y.val.tag⟩ : Sheet _ _) = _
      rw [z,add_zero,e]
      rfl
    · intro pm tm
      have qm := small tm ((aboard (S := stand x U F n) one).inLeft t)
      have ym := small tm ((aboard (S := stand x U F n) r).inRight t)
      have u' := compat.mp t
      have v : Compatible (⟨_,qm⟩ : (M).Packet) ⟨_,ym⟩ := compat.mpr u'
      exact trans k (h pm qm) (draw k hm hn press pay v t r one z
        (weight_zero (S := stand x U F n) u))
    · simp only [List.mem_cons, not_or] at hc
      exact (f c hc.2).pair (Away.of (w.disj hc.1) i) t

private lemma pull [Finite σ] (w : A.Licit (N) o θ R)
    {p q : (N).Packet} (g : p.val = ⟨A.origin,o⟩) (j : q.val = A.sheet o θ 0) :
    Back m p q := by
  obtain ⟨y,e,h,_⟩ := back_list k hm hn press pay w g (Atlas.order σ) (Finset.nodup_toList _)
  have : q = y := by
    suffices q.val = y.val by cases q; cases y; cases this; rfl
    rw [e,j,Atlas.sheet,show Atlas.tag o θ 0 = o by simp [Atlas.tag]]
    rfl
  exact this.symm ▸ h

theorem backward [Finite σ] (w : A.Licit (N) o θ R)
    (g : p = ⟨A.origin,o⟩) (j : q = A.sheet o θ 0) :
    Drawn pm qm pn qn :=
  pull k hm hn press pay w (p := ⟨_,pn⟩) (q := ⟨_,qn⟩) g j pm qm

end Taut
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
