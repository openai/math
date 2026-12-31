module

public import OAI.NumberTheory.Langlands.GM.Node
public import OAI.NumberTheory.Langlands.GM.WingMove
public import OAI.NumberTheory.Langlands.GM.WingTri

/-!
# Primitive spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

namespace Shape
variable (s : Shape ι J) {v : J → ℂ} {U : Submodule ℂ (J → ℂ)} {w μ : Weight G}


structure Flame (w : Weight G) (v : J → ℂ) : Prop where
  node : s.Node w v
  up : ∀ g ∈ UpWing G, s.play g v = v

def embers (w : Weight G) : Submodule ℂ (J → ℂ) where
  carrier := {v | s.Flame w v}
  zero_mem' := ⟨node_iff.mpr (by simp), fun _ _ => map_zero _⟩
  add_mem' := fun hx hy =>
    ⟨node_iff.mpr (fun t => by rw [map_add,hx.node.tor,hy.node.tor,smul_add]),
      fun g hg => by rw [map_add,hx.up g hg,hy.up g hg]⟩
  smul_mem' := fun _ _ hx =>
    ⟨node_iff.mpr (fun t => by rw [map_smul,hx.node.tor,smul_comm]),
      fun g hg => by rw [map_smul,hx.up g hg]⟩

variable {s} {a : (Matrix ι ι ℂ)ˣ} {θ : Whirl G}

lemma mem_embers : v ∈ s.embers w ↔ s.Flame w v := Iff.rfl

lemma Flame.end_mem (hv : s.Flame w v) (h : HasCut G) (f : Module.End ℂ (J → ℂ))
    (hf : ∀ g ∈ G, ∀ x, f (s.play g x) = s.play g (f x)) : s.Flame w (f v) :=
  ⟨node_iff.mpr (fun t => by rw [← hf _ (h.tor_mem t),hv.node.tor,map_smul]),
   fun g hg => by rw [← hf _ (idComp_le (h.wing_comp hg)),hv.up g hg]⟩

lemma Node.rotate (hv : s.Node w v) (h : Twirl a θ) : s.Node (θ w) (s.play a v) :=
  node_iff.mpr fun t => by rw [← play_mul,h.tor,play_mul,hv.tor,map_smul,tPre_apply]

lemma Flame.rotate (hv : s.Flame w v) (h : Steady a θ) : s.Flame (θ w) (s.play a v) := by
  refine ⟨hv.node.rotate h.toTwirl, fun u hu => ?_⟩
  have e := hv.up _ (h.inv.up_conj hu)
  rw [← play_mul, show u*a = a*(a⁻¹*u*a⁻¹⁻¹) by group, play_mul,e]

private lemma Node.play_entry (hv : s.Node w v) (i : J)
    (h : ∀ j, (s.act a - 1) i j ≠ 0 → s.grade G j ≠ w) :
    s.play a v i = v i := by
  have e : ((s.act a - 1) *ᵥ v) i = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_contra! he
    exact h j (left_ne_zero_of_mul he) (hv j (right_ne_zero_of_mul he))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at e
  exact e

lemma Node.down_slice (hv : s.Node w v) (ha : a ∈ DownWing G) (h : high w ≤ high μ) :
    s.slice μ (s.play a v) = s.slice μ v := by
  ext i
  simp only [slice_apply]
  split
  · rename_i e
    subst μ
    apply hv.play_entry
    rintro j he rfl
    exact (s.down_tri ha i j he).not_ge h
  · rfl

lemma Stable.exists_flame (hs : s.Stable G U) (h : HasCut G) (hne : U ≠ ⊥) :
    ∃ w : Weight G, ∃ v ∈ U, v ≠ 0 ∧ s.Flame w v := by
  classical
  let S := Finset.univ.filter fun i : J => ∃ v ∈ U, v i ≠ 0
  have mem (i) : i ∈ S ↔ ∃ v ∈ U, v i ≠ 0 := by simp [S]
  have ne : S.Nonempty := by
    by_contra he
    apply hne
    exact eq_bot_iff.mpr fun v hv => show v = 0 from funext fun i =>
      not_ne_iff.mp fun e => he ⟨i,(mem i).mpr ⟨v,hv,e⟩⟩
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => high (s.grade G i)) ne
  obtain ⟨x,hx,hxi⟩ := (mem i).mp hi
  let w := s.grade G i
  let v := s.slice w x
  have hv : v ∈ U := slice_mem (fun t => hs _ (h.tor_mem t) x hx) w
  have vn := s.node_slice w x
  have ne : v ≠ 0 := fun e => hxi (by simpa [v,slice_apply,w] using congrFun e i)
  refine ⟨w,v,hv,ne,vn,fun u hu => ?_⟩
  have sub : s.play u v - v ∈ U := U.sub_mem (hs u (idComp_le (h.wing_comp hu)) v hv) hv
  ext j
  by_contra e
  have hj := hm j ((mem j).mpr ⟨_, sub, sub_ne_zero.mpr e⟩)
  apply e
  refine vn.play_entry j (fun k he hk => ?_)
  exact (s.up_tri hu j k he).not_ge (by rwa [hk])
