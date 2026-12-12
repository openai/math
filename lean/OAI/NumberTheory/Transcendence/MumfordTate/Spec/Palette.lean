module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Sampling
import OAI.NumberTheory.Transcendence.Groups.Group.Rational

/-! The joint MT envelope: reductivity, formation via samples. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}


/-- Joint MT envelope of the Hodge slots on these routes. -/
def palette (X : V.Pan n) (S : Set (Route a)) : Subgroup (GL n ℂ) :=
  (gallery (fun i : S × HT => i.1.val) Prod.snd X).group

variable {b : Route a} {S : Set (Route a)}

lemma zClosed_palette : ZClosed (palette X S : Set (GL n ℂ)) :=
  RSys.zClosed_group _

lemma hue_le_palette (hb : b ∈ S) : hue X b ≤ palette X S := by
  refine X.mt_minimal _ zClosed_palette (RSys.definedOver_group _) fun t => ?_
  exact (gallery (fun i : S × HT => i.1.val) Prod.snd X).T_mem_group (⟨b,hb⟩,t)


lemma palette_le {G : Subgroup (GL n ℂ)} (hg : ZClosed (G : Set (GL n ℂ)))
    (h : ∀ b ∈ S, hue X b ≤ G) : palette X S ≤ G := by
  let H := ⨆ b : S, hue X b.val
  have hle : H ≤ G := iSup_le fun b => h b.val b.prop
  have hq : DefinedOver ℚ (H : Set (GL n ℂ)) := definedOver_iSup (fun _ => X.definedOver_mt _)
  refine le_trans ?_ ((zSubgroupClosure_le_iff hg).mpr (show (H : Set (GL n ℂ)) ⊆ (G : Set (GL n ℂ)) from hle))
  refine RSys.group_top_le _ (zClosed_zSubgroupClosure _) hq.zSubgroupClosure ?_
  rintro ⟨b,t⟩
  exact subset_zSubgroupClosure _ ((show hue X b.val ≤ H from le_iSup (fun c : S => hue X c.val) b) (X.T_mem_mt _ t))

lemma palette_singleton : palette X {b} = hue X b :=
  le_antisymm (palette_le (X.zClosed_mt _) (by rintro _ rfl; exact le_rfl))
    (hue_le_palette rfl)

lemma Mosaic.reductive_palette [StructureTheory] (h : Mosaic X) (hS : S.Nonempty) :
    Reductive (palette X S) :=
  (h.split (fun i : S × HT => i.1.val) Prod.snd ⟨(⟨_,hS.some_mem⟩, _), rfl⟩).reductive

lemma Holds.fixed {e : TensorExpr} {v} (h : Holds (X.eval e) b v) {g} (hg : g ∈ hue X b) :
    (e.eval g).val *ᵥ v = v := by
  rw [hue, RSys.mt_eq_zSubgroupClosureOver] at hg
  refine fixes_tensor_zSubgroupClosureOver e (holds_iff.mp h).1 ?_ _ hg

  rintro _ ⟨t,rfl⟩
  rw [← RSys.eval_T]
  exact (holds_iff.mp h).2 t


structure Sample (X : V.Pan n) (S : Set (Route a)) : Prop where
  nonempty : S.Nonempty
  covers : ∀ e, Covers (X.eval e) S

lemma Mosaic.sample_dense (h : Mosaic X) {D : Set (DOpen f)} (hd : Dense D) (ha : a ∈ D) :
    Sample X (atEnd a D) :=
  ⟨⟨rootRoute a,ha⟩, fun e => (h.eval e).dense hd ha⟩

variable [Chevalley]


lemma Sample.vector (k : Sample X S) (h : Mosaic X) :
    ∃ (e : TensorExpr) (v : e.idx n → ℂ), Tracks (X.eval e) v ∧
      ∀ g, g ∈ palette X S ↔ (e.eval g).val *ᵥ v = v := by
  obtain ⟨b,hb⟩ := k.nonempty
  obtain ⟨e,v,hv,-,he⟩ :=
    h.vector (fun i : S × HT => i.1.val) Prod.snd ⟨(⟨b,hb⟩, _),rfl⟩
  refine ⟨e,v,k.covers e v fun c hc => holds_iff.mpr ⟨hv, fun t => ?_⟩,he⟩
  rw [RSys.eval_T]
  exact (he _).mp (hue_le_palette hc (X.T_mem_mt _ t))


lemma Sample.full (k : Sample X S) (h : Mosaic X) :
    palette X S = palette X Set.univ := by
  refine le_antisymm (palette_le zClosed_palette (fun _ _ => hue_le_palette trivial))
    (palette_le zClosed_palette fun b _ g hg => ?_)
  obtain ⟨e,v,hv,he⟩ := k.vector h
  exact (he g).mpr ((hv.lasts b).fixed hg)


private def script : TensorExpr → List ℕ
  | .x => [0]
  | .one => [1]
  | .plus d e => 2 :: script d ++ script e
  | .tens d e => 3 :: script d ++ script e
  | .dual e => 4 :: script e

omit [Chevalley] in
private lemma script_inj {d e : TensorExpr} {u v} (h : script d ++ u = script e ++ v) :
    d = e ∧ u = v := by
  induction d generalizing e u v <;> cases e <;> simp [script] at h ⊢
  all_goals try assumption
  all_goals try (rename_i i j _ _; obtain ⟨a,b⟩ := i h; obtain ⟨c,d⟩ := j b; exact ⟨⟨a,c⟩,d⟩)
  rename_i i _
  exact i h


lemma Mosaic.most_full (c : GlobalCDK) (hV : LoopLaw V) (h : Mosaic X) :
    Most (fun z => ∀ b : Route a, b.1.val = z → hue X b = palette X Set.univ) := by
  have := (show Function.Injective script from
    fun _ _ he => (script_inj (congrArg (· ++ []) he)).1).countable
  refine (Most.all fun e => (h.eval e).single c hV).mono fun z hz b hb => ?_
  rw [← palette_singleton]
  exact Sample.full ⟨Set.singleton_nonempty _, fun e => hz e b hb⟩ h

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
