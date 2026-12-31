module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Classes
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPair

/-! # Action of correspondences on marked cycles -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
variable {u v w : List (Step n E)} {T U : Space k}
variable [Finite E] [BM (Space k)] [Biv (Space k)] [Good (pt k)]
    [MarkActionLaws p k n E]
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

namespace MarkCH
open marked

def run (α : Corr p k u v) (h : BProper T.toPt) (f : T ⟶ marked p k σ u) :
    CH T →ₗ[ℚ] W →ₗ[ℂ] MarkCH ρ v :=
  Coin.track _ _ h (MarkActionLaws.proper u v) α (f ≫ forget ..) (marked.next f v)

lemma run_def (α : Corr p k u v) (h : BProper T.toPt) (f : T ⟶ marked p k σ u) (x : CH T) :
    have := good_pt h
    run ρ α h f x =
      of ρ (proper_toPt ((MarkActionLaws.proper u v).base (pb.isPullback _ _)) h)
        (marked.next f v) (α.act (pb.isPullback _ _) x) := rfl

lemma run_push (α : Corr p k u v) (ht : BProper T.toPt) (hu)
    (f : U ⟶ marked p k σ u) {c : T ⟶ U} (hc : BProper c) (x : CH T) :
    run ρ α hu f (BM.push c x) = run ρ α ht (c ≫ f) x := by
  refine Coin.track_push _ _ _ _ _ _ hc rfl ?_ _
  intro d h _
  apply marked.ext
  exact congrArg (· ≫ pair.snd ..) h


lemma run_act (α : Corr p k u v) (ht)
    (f : T ⟶ marked p k σ u) (j) (x : CH T) (m : W) :
    run ρ α ht (f ≫ marked.translate j u) x (ρ j m) = run ρ α ht f x m := by
  have := good_pt ht
  have t := (pb.isPullback (pair.fst p k u v) (f ≫ forget ..))
  have t' : IsPullback (pb.fst (pair.fst p k u v) (f ≫ forget ..) ≫ pair.translate j u v)
      (pb.snd ..) (pair.fst ..) ((f ≫ marked.translate j u) ≫ forget ..) :=
    t.paste_horiz (pair.isPullback_translate j u v)
  rw [run_def ρ _ _ f]
  unfold run
  rw [Coin.track_act _ _ _ _ _ _ t']
  have e : α.act t' x = α.act t x := by
    conv_rhs => rw [← MarkActionLaws.translate j α, Op.base_act]
    rfl
  rw [e]
  exact translate ρ _ (marked.next f v) j _ _

def actor (α : Corr p k u v) : MarkCH ρ u →ₗ[ℂ] MarkCH ρ v :=
  Coin.Family.lift {
    app h f := (run ρ α h f).toAddMonoidHom
    push hc f ht hu x := run_push ρ α ht hu f hc x
    act f j ht x m := run_act ρ α ht f j x m
  }

lemma actor_of (α : Corr p k u v) (ht) (f : T ⟶ marked p k σ u) (x : CH T) (m : W) :
    actor ρ α (of ρ ht f x m) = run ρ α ht f x m := by
  unfold actor
  rw [Coin.Family.lift_of]
  rfl


lemma actor_add (α β : Corr p k u v) :
    actor ρ (α + β) = actor ρ α + actor ρ β := by
  refine ext ρ fun T h f x m => ?_
  simp only [LinearMap.add_apply, actor_of, run_def, Op.add_act, map_add]

/-- Marked action. -/
def act : Corr p k u v →ₗ[ℚ] MarkCH ρ u →ₗ[ℂ] MarkCH ρ v :=
  (AddMonoidHom.mk' _ (actor_add ρ)).toRatLinearMap

lemma act_run (α : Corr p k u v) (ht)
    (f : T ⟶ marked p k σ u) (x : CH T) (m : W) :
    act ρ α (of ρ ht f x m) = run ρ α ht f x m := actor_of ..

lemma act_of (α : Corr p k u v) (h : BProper T.toPt) (f : T ⟶ marked p k σ u)
    (x : CH T) (m : W) :
    have := good_pt h
    act ρ α (of ρ h f x m) =
      of ρ (proper_toPt ((MarkActionLaws.proper u v).base (pb.isPullback _ _)) h)
        (marked.next f v) (α.act (pb.isPullback _ _) x) m :=
  actor_of ..

lemma act_grade {α : Corr p k u v} {i j : ℤ} (ha : α.HasDegree i) {x : MarkCH ρ u}
    (hx : x ∈ grade ρ u j) : act ρ α x ∈ grade ρ v (j-i) := by
  suffices grade ρ u j ≤ (grade ρ v (j-i)).comap (act ρ α) from this hx
  refine (Coin.grade_le ..).mpr ?_
  intro T h f x m hx
  rw [Submodule.mem_comap, act_of]
  have := good_pt h
  exact Coin.mem_grade _ _ _ _ (ha _ hx) _


variable [ProperCancel (Space k)]

lemma act_post [Good T] {N : Space k} {a : N ⟶ chain p k u} (ha : BProper a)
    (α : Op a) (j : N ⟶ pair p k u v) (e : j ≫ pair.fst .. = a)
    (ht : BProper T.toPt) (f : T ⟶ marked p k σ u)
    {b : U ⟶ N} {s : U ⟶ T} (t : IsPullback b s a (f ≫ forget ..))
    {g : U ⟶ marked p k σ v} (eq : g ≫ forget .. = b ≫ j ≫ pair.snd ..)
    (x : CH T) (m : W) :
    act ρ (α.post j e) (of ρ ht f x m) =
      of ρ (proper_toPt (ha.base t) ht) g (α.act t x) m := by
  rw [act_run, run, Coin.track_post_act _ _ _ ha _ _ _ _ t]
  congr 3
  exact marked.ext eq.symm

lemma act_id :
    act ρ (Corr.id p k u) = LinearMap.id := by
  refine ext ρ fun T h f x m => ?_
  have := good_pt h
  erw [Corr.id, Corr.graph, act_post _ (.id _) _ _ _ _ _ (.id_vert _) (g := f) rfl, Op.unit_act]
  rfl


lemma act_then (α : Corr p k u v) (β : Corr p k v w) :
    act ρ (Corr.thenCorr α β) = act ρ β ∘ₗ act ρ α := by
  refine ext ρ fun T h f x m => ?_
  rw [LinearMap.comp_apply, act_run, act_of, act_run]
  refine LinearMap.congr_fun (Coin.track_bind _ _ h (MarkActionLaws.proper ..) α
    (MarkActionLaws.proper ..) β _ (j := Corr.outer ..) rfl (d := marked.next f v ≫ forget ..) rfl
    ?_ x) m
  exact fun _ _ _ => marked.ext rfl

lemma act_transfer (e : u = v) :
    act ρ (Corr.cast rfl e (Corr.id p k u)) = transfer ρ e := by
  subst v
  rw [Corr.cast_refl, act_id]; rfl

omit [ProperCancel (Space k)] in
lemma act_cast {r : List (Step n E)} (e : u = r) (e' : v = w) (α : Corr p k u v) :
    act ρ (Corr.cast e e' α) ∘ₗ transfer ρ e =
    transfer ρ e' ∘ₗ act ρ α := by
  subst r w; rfl

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
