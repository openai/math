module

public import OAI.NumberTheory.Langlands.GM.SceneEval

/-!
# Support-face lifting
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

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}

namespace Station
open LAG
variable {s : Station G} {w v : Weight G} {D : Subfield ℂ} {x : (Matrix ι ι ℂ)ˣ}


private lemma project {R S : Type} [AddCommGroup R] [AddCommGroup S]
    [Module.Finite ℤ R] [Module.IsTorsionFree ℤ S] (f : R →+ S) :
    ∃ p : R →+ R, (∀ w, f (p w) = 0) ∧ ∀ w, f w = 0 → p w = w := by
  let g := f.toIntLinearMap.rangeRestrict
  obtain ⟨j,hj⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (LinearMap.surjective_rangeRestrict _))
  refine ⟨(LinearMap.id - j.comp g).toAddMonoidHom,fun w => ?_, fun w hw => ?_⟩
  · change f (w - j (g w)) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hj (g w)).symm
  · change w - j (g w) = w
    rw [show g w = 0 from Subtype.ext hw,map_zero,sub_zero]

lemma realize (hd : Diadem G) (m : Weight G → ℂ)
    (hm : ∀ w ∈ s.cone, m w ∈ D)
    (h0 : m 0 = 1) (h : ∀ w ∈ s.cone, ∀ v ∈ s.cone, m (w+v) = m w * m v) :
    ∃ r : Scene G, (∀ w, r.1 w ∈ D) ∧ (∀ i, r.2 i ∈ D) ∧
      ∀ w ∈ s.cone, s.mono w r = m w := by
  classical
  let P : AddSubmonoid (Weight G) := {
    carrier := {w | w ∈ s.cone ∧ m w ≠ 0}
    zero_mem' := ⟨s.cone.zero_mem,by simp [h0]⟩
    add_mem' hw hv := ⟨s.cone.add_mem hw.1 hv.1,
      by rw [h _ hw.1 _ hv.1]; exact mul_ne_zero hw.2 hv.2⟩ }
  let inactive (i : Key G) := ∀ w ∈ P, hook i.val w = 0
  let Z (i : Key G) : ℂ := if inactive i then 0 else 1
  let f : Weight G →+ Weight G × ({i // i ∈ s.l ∧ inactive i} → ℤ) :=
    (s.θ.toAddMonoidHom - AddMonoidHom.id _).prod (AddMonoidHom.pi (fun i => hook i.val.val))
  obtain ⟨p,hp,pm⟩ := project f
  have shift (w) : ∃ b ∈ P, p w + b ∈ s.cone := by
    have d := congrArg Prod.fst (hp w)
    change s.θ (p w) - p w = 0 at d
    have aux (I : Finset (Key G)) (hi : ∀ i ∈ I, i ∈ s.l) :
        ∃ b ∈ P, ∀ i ∈ I, 0 ≤ hook i.val (p w + b) := by
      induction I using Finset.induction_on with
      | empty => exact ⟨0,P.zero_mem,by simp⟩
      | @insert i I _ ih =>
        obtain ⟨b,hb,he⟩ := ih (fun j hj => hi j (Finset.mem_insert_of_mem hj))
        by_cases hz : inactive i
        · refine ⟨b,hb,?_⟩
          have e : hook i.val (p w) = 0 :=
            congrFun (congrArg Prod.snd (hp w)) ⟨i,hi i (by simp),hz⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with eq|hj
          · rw [eq,map_add,hz b hb,e,add_zero]
          exact he _ hj
        unfold inactive at hz
        push Not at hz
        obtain ⟨v,hv,hne⟩ := hz
        obtain ⟨n,hn⟩ := exists_lt_nsmul
          (lt_of_le_of_ne (hv.1.2.hook_nonneg hd i) hne.symm)
          (-hook i.val (p w + b))
        refine ⟨_, P.add_mem hb (P.nsmul_mem hv n), ?_⟩
        intro j hj
        rw [← add_assoc,map_add,map_nsmul]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [add_comm]; exact neg_le_iff_add_nonneg.mp hn.le
        exact add_nonneg (he j hj) (nsmul_nonneg (hv.1.2.hook_nonneg hd j) n)
    obtain ⟨b,hb,he⟩ := aux s.l.toFinset (fun _ hi => List.mem_toFinset.mp hi)
    have e : s.θ (p w + b) = p w + b := by rw [map_add,sub_eq_zero.mp d,hb.1.1]
    exact ⟨b,hb,e,s.wheel.dom _ e fun i hi => he i (List.mem_toFinset.mpr hi)⟩
  choose b hb he using shift
  let t w := m (p w + b w) / m (b w)
  have ht (w v) (hv : v ∈ P) (hv' : p w + v ∈ s.cone) :
      t w = m (p w + v) / m v := by
    apply (div_eq_div_iff (hb w).2 hv.2).mpr
    rw [← h _ (he w) _ hv.1,← h _ hv' _ (hb w).1, add_right_comm]
  have fix (w) (hw : w ∈ s.cone) (hf : f w = 0) : t w = m w := by
    rw [ht w 0 P.zero_mem (by rwa [add_zero,pm w hf]),add_zero,pm w hf,h0,div_one]
  have add (w v) : t (w+v) = t w * t v := by
    have e : p (w+v) + (b w + b v) = (p w + b w) + (p v + b v) := by rw [map_add]; abel
    rw [ht _ _ (P.add_mem (hb w) (hb v)) (e.symm ▸ s.cone.add_mem (he w) (he v)), e,
      h _ (he w) _ (he v), h _ (hb w).1 _ (hb v).1,mul_div_mul_comm]
  let T : Tor G := {
    toFun := t
    map_add_eq_mul' := add
    map_zero_eq_one' := (fix 0 s.cone.zero_mem (map_zero f)).trans h0 }
  refine ⟨(T,Z),fun w => D.div_mem (hm _ (he w)) (hm _ (hb w).1), fun i => ?_,fun w hw => ?_⟩
  · change Z i ∈ D
    simp [Z]; split <;> simp
  change t w * drift s.l w Z = m w
  by_cases hh : ∀ i ∈ s.l, inactive i → hook i.val w = 0
  · have e : f w = 0 :=
      Prod.ext (sub_eq_zero.mpr hw.1) (funext fun i => hh _ i.prop.1 i.prop.2)
    have de : drift s.l w Z = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      unfold Z
      split
      · rename_i hz; rw [hh i (List.mem_toFinset.mp hi) hz,zpow_zero]
      · exact one_zpow _
    rw [de,mul_one,fix w hw e]
  push Not at hh
  obtain ⟨i,hi,hz,hne⟩ := hh
  have de : drift s.l w Z = 0 := by
    apply Finset.prod_eq_zero (List.mem_toFinset.mpr hi)
    rw [show Z i = 0 from ite_eq_left hz,_root_.zero_zpow _ hne]
  rw [de,mul_zero]
  exact (not_ne_iff.mp fun hmw => hne (hz w ⟨hw,hmw⟩)).symm
