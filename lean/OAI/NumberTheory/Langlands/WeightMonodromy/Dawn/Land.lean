module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Theorem
public import OAI.NumberTheory.Langlands.AR.UltraQuotAPI
public import OAI.NumberTheory.Langlands.Search.Catch
import OAI.NumberTheory.Langlands.AR.LooseQuo

/-!
# Ladder receiving a search cut

Take search subrows in the loose systems and trace to the admissible
limit. Repack ranks using the inclusion of each subrow.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
open Filter Search

variable {V : Type} {n : V → ℝ} {Ω : Type} {l : Panel.Law Ω}

abbrev Interior.ar {D : Deck n Ω} {h : D.ladder.Good l} (_ : Interior D h) :=
  (h.loose .base).R 0

structure Prune (D : Deck n Ω) (h : D.ladder.Good l) (k : D.L) where
  sub : Interior D h
  e : RankIcc (bot_le (a := k)) ≃o Sb (sub.ar.gen sub.Y)
  rank (u) : rk (e u) = rk u
  degree (u) : sub.ar.d sub.Y (e u) = D.degree u.val
  rect (v) (w) (u) :
    ((sub.dim v).emb w) ((sub.hall v).prism.rect w (e u)) =
      (D.hall v).prism.rect w u.val

lemma eqv {R : AR n} {X Y : R.C} {i : Mor Y X}
    (hs : R.Strict i) (hm : (R.gen.map i).Monic)
    {k : Sb (R.gen X)} (hk : (R.gen.map i).range = k) :
    ∃ e : RankIcc (bot_le (a := k)) ≃o Sb (R.gen Y),
      (∀ u, rk (e u) = rk u) ∧ (∀ u, R.d Y (e u) = R.d X u.val) ∧
        ∀ u, (R.gen.map i).push (e u) = u.val := by
  let f := R.gen.map i
  subst k
  have h (u : RankIcc (bot_le (a := f.range))) :
      f.push (f.pull u.val) = u.val :=
    (f.push_pull _).trans (inf_eq_left.mpr u.upper)
  refine ⟨{
    toFun := fun u => f.pull u.val
    invFun := fun v => ⟨f.push v,bot_le,f.push_le_range _⟩
    left_inv := fun x => RankIcc.ext (h x)
    right_inv := hm.pull_push
    map_rel_iff' := fun {x y} => ⟨fun hh => by
      show x.val ≤ y.val; rw [← h x,← h y]; exact f.push_mono hh,
      fun hh => f.pull_mono hh⟩ }, fun u => ?_, fun u => ?_, h⟩
  · have he : rk (f.push (f.pull u.val)) = rk (f.pull u.val) :=
      (len R.G).sb_push_monic hm _
    simpa [h, RankIcc.rk_eq] using he.symm
  · simpa [hm.ker] using hs.pull u.upper

lemma prune [Win.RoomAPI] {D : Deck n Ω} (h : D.ladder.Good l) {k : D.L}
    (hk : D.degree k ≠ ⊥) : Nonempty (Prune D h k) := by
  let Z := h.loose .base
  obtain ⟨Y,i,hs,hm,hr,-⟩ := D.ar.loose_sub .base (h.whole .base 0 D.X) k hk (by simp)
  obtain ⟨e,he,hd,hp⟩ := eqv hs hm hr
  let sub : Interior D h :=
    ⟨Y,i,hm,hs,fun v => (Z.R 0).rooms (Z.clock 0) v Y⟩
  refine ⟨sub,e,he,hd,fun v w u => ?_⟩
  have hh := sub.strict.dims sub.monic (sub.hall v) (D.hall v) w (e u)
  exact hh.trans (congrArg _ (hp u))

namespace Prune

variable {D : Deck n Ω} {h : D.ladder.Good l} {k : D.L} (p : Prune D h k)

def prism (v : V) :
    Prism (RankIcc (bot_le (a := k))) (0 : p.sub.hall v) where
  rect w u := (p.sub.hall v).prism.rect w (p.e u)
  rect_mono w := ((p.sub.hall v).prism.rect_mono w).comp p.e.monotone
  rk_rect _ _ := (Prism.rk_rect ..).trans (p.rank _)
  layer_rect g _ := (p.sub.hall v).prism.layer_rect g _
  mass := by rw [(p.sub.hall v).prism.mass, ← p.rank]; simp

lemma length : len p.sub.ar.G (p.sub.ar.gen p.sub.Y) = rk k := by
  simpa [RankIcc.rk_eq] using p.rank ⊤

lemma total : p.sub.ar.d p.sub.Y ⊤ = D.degree k := by
  simpa using p.degree ⊤

lemma dims (v) : (D.hall v).prism.Dims (p.prism v) RankIcc.val (p.sub.dim v) :=
  p.rect v

end Prune

variable {I : Type} {U : UFrame I} {c : I → ℝ}
  {A : I → Deck n Ω} {h : ∀ i, (A i).ladder.Good l} {k : ∀ i, (A i).L}

structure Berth (U : UFrame I) (c : I → ℝ)
    (p : ∀ i, Prune (A i) (h i) (k i)) extends Deck n Ω where
  good : ladder.Good l
  quotients : toDeck.ar.HasQuotients
  trace : AR.TraceLadder U c (fun i => (h i).loose .base)
    (fun i => (p i).sub.Y) ladder X

namespace Berth

variable {p : ∀ i, Prune (A i) (h i) (k i)} (b : Berth U c p)

def rep : RankLimit U (fun i => RankIcc (bot_le (a := k i))) c b.L :=
  b.trace.base.gen.repack (fun i => (p i).e) (OrderIso.refl _) 1 one_ne_zero
    (fun i x => ((p i).rank x).trans (one_mul _).symm)
    (fun _ => one_mul _)

abbrev limit (v) :=
  b.trace.base_clock.btLimit (fun i => (p i).sub.hall v) (b.hall v)

lemma limits (v) : Prism.Limits (fun i => (p i).prism v) (b.hall v).prism b.rep (b.limit v) :=
  fun w x => b.trace.base_clock.limits (fun i => (p i).sub.hall v) (b.hall v)
    w (fun i => (p i).e (x i))

lemma neutral : b.degree.Neutral := ⟨(b.good.flat 0).d_nonpos b.X, (b.good.flat 0).d_top b.X⟩

lemma relax : b.rep.Relaxes (fun i u => (A i).degree u.val) b.degree where
  upper x := by
    have ht : ∃ z, Tendsto (fun i => ↑(c i) * (A i).degree (x i).val) U.f (nhds z) :=
      ⟨_,(U.ultra.map _).le_nhds_lim⟩
    obtain ⟨z,hz⟩ := ht
    refine ⟨z,b.trace.base.bound (fun i => (p i).e (x i)) ?_,hz⟩
    exact hz.congr fun i => congrArg _ ((p i).degree _).symm
  attain y _ := by
    obtain ⟨x,hx,h⟩ := b.trace.base.attains y
    choose v hv using fun i => (p i).e.surjective (x i)
    obtain rfl : (fun i => (p i).e (v i)) = x := funext hv
    exact ⟨v,hx,h.congr fun i => congrArg _ ((p i).degree _)⟩

end Berth

variable [U.CI] [AR.UltraQuotAPI] [Win.RoomAPI]

lemma dock (p : ∀ i, Prune (A i) (h i) (k i)) (pos : ∀ i, 0 < c i) {m : ℝ}
    (mass : Tendsto (fun i => c i * rk (k i)) U.f (nhds m))
    (cheap : Tendsto (fun i => ↑(c i) * (A i).degree (k i)) U.f (nhds 0)) :
    Nonempty (Berth U c p) := by
  obtain ⟨W,good,q,a⟩ := AR.UltraQuotAPI.exists_ladder U c pos _ l
    (fun i => (h i).loose_nonpos .base (by simp))
  have adm : AR.Admissible U c (fun i => (p i).sub.ar) (fun i => (p i).sub.Y) := by
    refine ⟨⟨m+1,?_⟩, cheap.congr fun i => congrArg _ (p i).total.symm⟩
    filter_upwards [mass.eventually (ge_mem_nhds (show m < m+1 by simp))] with i hi
    rw [(p i).length]
    exact hi
  obtain ⟨Y,t⟩ := a _ adm
  exact ⟨⟨W,(W.R 0).rooms _,Y⟩, good,q, Classical.choice t⟩

public theorem land [Prism.FluidAPI] [BT.AptAPI.{0}]
    {R : AR n} {s : R.Stationary} {B : R.Rooms s} {x : R.C}
    {f : PosReal → Stage B x Ω} (hf : ∀ Λ, (f Λ).Valid Λ.val l)
    {Prize : Score (Sb (R.gen x)) → Prop}
    (hn : ∀ v, 0 < n v)
    (Λ : I → PosReal) {k : ∀ i, (f (Λ i)).L}
    (t : Catch U (R.degree x) (fun i => (Λ i).val) (fun i => (f (Λ i)).degree)
      (fun i => (f (Λ i)).H) Prize k c) :
    ∃ D : Cartridge B x Ω, D.Valid l ∧ (∀ g, Prize g → D.comp.Rec g) ∧
      Nonempty (Trail f l D) := by
  let p i := Classical.choice (prune (hf (Λ i)).tower (t.finite i))
  obtain ⟨b⟩ := dock p t.pos t.mass t.cheap
  obtain ⟨C,bk,recog⟩ := t.recover b.rep b.neutral b.relax
  have echo v := bk.echo (C := C) (hn v) (fun i => (hf (Λ i)).loc v)
    (fun i => (p i).dims v) (b.limits v)
  choose res hres using fun v => (echo v).2
  let path : Path f l b.toDeck :=
    ⟨hf,I,U,inferInstance,c,t.pos,Λ,fun i => (p i).sub,b.trace⟩
  exact ⟨⟨b.toDeck,C,res⟩,⟨b.good,b.quotients⟩,recog,
    ⟨path, (fun v => (echo v).1), hres⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
