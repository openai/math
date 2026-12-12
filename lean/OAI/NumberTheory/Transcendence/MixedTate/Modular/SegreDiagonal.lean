module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegrePBF
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

/-!
# The Segre embedding on Betti cohomology

Our computation is via its two restrictions along coordinate points,
which are coordinate embeddings, then Künneth and the binomial theorem. We apply this to show
that the line test formula for Segre follows by probes (maps out of
trivial subbundles and graph-like maps out of tautological ones). The last section prepares some scheme-theoretic
coordinate calculations for constructing those probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry PSpace
open Function LB Cell

variable {k : Type} [Field k] {α β : Type} [Finite α] [Finite β]
variable {X : SchFT k}

abbrev absProj (f : X ⟶ projSp k α) := f.hom ≫ relSnd α (Sp k)

variable (k α β) in
def sg : (projSp k α).prod (projSp k β) ⟶ projSp k (α × β) :=
  relLift _ (prod.lift (absProj (SFT.fst _ _)) (absProj (SFT.snd _ _)) ≫ segre α β)

lemma coords_sg {f : X ⟶ projSp k α} {g : X ⟶ projSp k β} {u v}
    (hf : HasCoords (absProj f) u) (hg : HasCoords (absProj g) v) :
    HasCoords (absProj (SFT.pair f g ≫ sg k α β)) (fun ij => u ij.1 * v ij.2) := by
  rw [sg, comp_relLift, absProj, relLift_snd, ← Category.assoc, prod.comp_lift,
    absProj, ← Category.assoc, ← SFT.comp_hom, SFT.pair_fst,
    absProj, ← Category.assoc, ← SFT.comp_hom, SFT.pair_snd]
  exact hf.segre hg

lemma coords_id : HasCoords (absProj (𝟙 (projSp k α))) (relX (Sp k)) := by
  rw [absProj, SFT.id_hom, Category.id_comp]
  exact hasCoords_relX _

open scoped Matrix

lemma coords_emb {α : Type} [Fintype α] (e : α ↪ β) :
    HasCoords (absProj (relEmb (Sp k) e)) (embMat _ e *ᵥ relX (Sp k)) := by
  let := Fintype.ofFinite β
  rw [relEmb_eq]
  have h := hasCoords_relMat (S := Sp k) _ (embMat_inj e)
  rw [map_embMat,map_embMat] at h
  exact h

section Sections
variable (X) [DecidableEq β]

omit [Finite β] in
lemma axis_coords (j : β) :
    LineBundle.Generates (1 : X.X.Line) (fun b => if b = j then 1 else 0) where
  reg b := by
    split
    · exact LineBundle.reg_one _
    · exact LineBundle.reg_zero _
  exists_isUnit x := ⟨j,by rw [ite_eq_left rfl]; exact isUnit_one⟩

def vert (j : β) : X ⟶ projSp k β :=
  relLift _ (axis_coords X j).hom

lemma coords_vert (j : β) :
    HasCoords (absProj (vert X j)) (fun b => if b = j then 1 else 0) := by
  rw [vert,absProj,relLift_snd]
  exact LineBundle.Generates.hasCoords _

lemma comp_vert {Y} (f : X ⟶ Y) (j : β) : f ≫ vert Y j = vert X j := by
  apply rel_ext
  refine ((coords_vert X j).unique ?_).symm
  rw [SFT.comp_hom,Category.assoc]
  have h := (coords_vert Y j).comp f.hom
  simpa only [apply_ite, map_one, map_zero] using h

variable (k α) in
lemma sg_left (j : β) :
    SFT.pair (𝟙 _) (vert _ j) ≫ sg k α β =
      relEmb _ ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩ := by
  let := Fintype.ofFinite α
  let e : α ↪ α × β := ⟨fun i => (i, j), fun _ _ h => congrArg Prod.fst h⟩
  change _ = relEmb _ e
  apply rel_ext
  refine (coords_sg coords_id (coords_vert _ j)).unique ?_
  convert! coords_emb (k := k) e using 1
  funext ⟨i,b⟩
  by_cases h : b = j
  · subst b
    erw [show (i,j) = e i from rfl, embMat_mulVec_at]
    change relX (Sp k) i * (if j = j then 1 else 0) = relX (Sp k) i
    rw [ite_eq_left rfl]
    exact mul_one _
  · have he : (i,b) ∉ Set.range e := by
      rintro ⟨i', hi⟩
      exact h (congrArg Prod.snd hi).symm
    erw [embMat_mulVec_out _ _ he]
    change relX (Sp k) i * (if b = j then 1 else 0) = 0
    rw [ite_eq_right h]
    exact mul_zero _

variable (k α) in
lemma sg_right (i : β) :
    SFT.pair (vert _ i) (𝟙 _) ≫ sg k β α =
      relEmb _ ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩ := by
  let := Fintype.ofFinite α
  let e : α ↪ β × α := ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩
  change _ = relEmb _ e
  apply rel_ext
  refine (coords_sg (coords_vert _ i) coords_id).unique ?_
  convert! coords_emb (k := k) e using 1
  funext ⟨a,j⟩
  by_cases h : a = i
  · subst a
    erw [show (i,j) = e j from rfl, embMat_mulVec_at]
    change (if i = i then 1 else 0) * relX (Sp k) j = relX (Sp k) j
    rw [ite_eq_left rfl]
    exact one_mul _
  · have he : (a,j) ∉ Set.range e := by
      rintro ⟨j', hj⟩
      exact h (congrArg Prod.fst hj).symm
    erw [embMat_mulVec_out _ _ he]
    change (if a = i then 1 else 0) * relX (Sp k) j = 0
    rw [ite_eq_right h]
    exact zero_mul _

lemma pb_vert {s : k →+* ℂ} (j : β) (x) : pb s 2 (vert X j) x = 0 := by
  rw [← comp_vert X X.toBase j, ← pb_pb, (pure_unit s (i := 2) (by decide)).elim (pb s 2 _ _) 0, map_zero]

end Sections

namespace HP
variable {s : k →+* ℂ} (p : HP s) [KunB]

include p in
lemma degTwo (z : HS s ((projSp k α).prod (projSp k β)) 2) :
    ∃ x y, z = pb s 2 (SFT.fst _ _) x + pb s 2 (SFT.snd _ _) y := by
  obtain ⟨z,rfl⟩ := (isoH s 2 (μiso ..).symm).surjective z
  rw [isoH_apply,Iso.symm_hom]
  induction z using crossB_induction with
  | zero => exact ⟨0,0,by simp⟩
  | add _ _ hx hy =>
    obtain ⟨x,y,e⟩ := hx
    obtain ⟨u,v,f⟩ := hy
    exact ⟨x+u,y+v,by rw [map_add,e,f,map_add,map_add]; abel⟩
  | cross i j e x y =>
    change ∃ _ _, res _ _ _ (cross s e x y) = _
    rw [cross_prod]
    by_cases i0 : Slot (Nat.card α) i
    swap
    · rw [(p.van i0).elim x 0]
      exact ⟨0,0,by simp⟩
    by_cases j0 : Slot (Nat.card β) j
    swap
    · rw [(p.van j0).elim y 0]
      exact ⟨0,0,by simp⟩
    have : i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 := by
      obtain ⟨_,ei⟩ := i0.exists_nat
      obtain ⟨_,ej⟩ := j0.exists_nat
      omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨a,rfl⟩ := p.span x
      exact ⟨0,a • y,by simp only [p.zero,map_zero,map_smul,zero_add,
        LinearMap.smul_apply,pb_scalarOne,scalarOne_cup]⟩
    · obtain ⟨a,rfl⟩ := p.span y
      exact ⟨a • x,0,by simp only [p.zero,map_zero,map_smul,add_zero,pb_scalarOne,cup_scalarOne]⟩

variable (α β) [Nonempty α] [Nonempty β] in
lemma sg_two : pb s 2 (sg k α β) (p.hp (α × β) 2) =
    pb s 2 (SFT.fst _ _) (p.hp α 2) + pb s 2 (SFT.snd _ _) (p.hp β 2) := by
  classical
  obtain ⟨i⟩ : Nonempty α := inferInstance
  obtain ⟨j⟩ : Nonempty β := inferInstance
  obtain ⟨x,y,e⟩ := p.degTwo (pb s 2 (sg k α β) (p.hp (α × β) 2))
  rw [e]
  have a := congrArg (pb s 2 (SFT.pair (𝟙 _) (vert _ j))) e
  have b := congrArg (pb s 2 (SFT.pair (vert _ i) (𝟙 _))) e
  rw [pb_pb,sg_left,map_add,pb_pb,pb_pb,SFT.pair_fst,SFT.pair_snd,pb_vert,
    add_zero,pb_id] at a
  rw [pb_pb,sg_right,map_add,pb_pb,pb_pb,SFT.pair_fst,SFT.pair_snd,pb_vert,
    zero_add,pb_id] at b
  rw [← a,← b]
  congr 2
  · exact p.natural _ _
  · exact p.natural _ _

end HP

namespace HP

variable {s : k →+* ℂ} (p : HP s) (α β) {d m : ℤ}

def mix (d : ℤ) (a : ℕ) : HS s ((projSp k α).prod (projSp k β)) d :=
  cup s (sub_add_cancel ..)
    (pb s _ (SFT.fst _ _) (p.hp α (d-2*a)))
    (pb s _ (SFT.snd _ _) (p.hp β (2*a)))

lemma mix_eq (a : ℕ) {i : ℤ} (e : i+2*a=d) :
    cup s e (pb s i (SFT.fst _ _) (p.hp α i)) (pb s _ (SFT.snd _ _) (p.hp β _)) =
    p.mix α β d a := by
  obtain rfl : i=d-2*a := by omega
  rfl

lemma mix_left (a : ℕ) (ha : 2 * (a:ℤ) ≤ m) (e : m+2=d) :
    cup s e (p.mix α β m a) (pb s 2 (SFT.fst _ _) (p.hp α 2)) = p.mix α β d a := by
  rw [mix,mix,cup_assoc s _ rfl,cup_comm s (show 2 * (a:ℤ) + 2 = _ by rfl)
    (even_two_mul _), ← cup_assoc s (show m-2*a+2=d-2*a by omega) _ (sub_add_cancel ..),
    ← pb_cup, ← p.next α (by omega) (show m-2*a+2=d-2*a by omega)]

lemma mix_right (a : ℕ) (e : m+2=d) :
    cup s e (p.mix α β m a) (pb s 2 (SFT.snd _ _) (p.hp β 2)) = p.mix α β d (a+1) := by
  rw [mix,cup_assoc s _ (show 2 * (a:ℤ) + 2 = 2 * ((a+1:ℕ):ℤ) by omega), ← pb_cup,
    ← p.next β (by omega)]
  exact p.mix_eq _ _ _ _

lemma mix_high (d : ℤ) (a : ℕ) (h : Nat.card β ≤ a) : p.mix α β d a = 0 := by
  rw [mix,p.hp_zero (ι := β) ((slot_even ..).not.mpr (not_lt.mpr h)),map_zero,map_zero]

lemma pascal {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : ℕ → M) (j : ℕ) :
    ∑ a ∈ Finset.range (j+1), (j.choose a : ℂ) • (f a + f (a+1)) =
    ∑ a ∈ Finset.range (j+2), ((j+1).choose a : ℂ) • f a := by
  have z : ∑ a ∈ Finset.range (j+1), (j.choose a : ℂ) • f a =
      ∑ a ∈ Finset.range (j+2), (j.choose a : ℂ) • f a := by
    rw [Finset.sum_range_succ _ (j+1), Nat.choose_eq_zero_of_lt (show j < j+1 by omega),
      Nat.cast_zero,zero_smul,add_zero]
  simp only [smul_add,Finset.sum_add_distrib]
  rw [z,Finset.sum_range_succ' _ (j+1),Finset.sum_range_succ' _ (j+1)]
  simp only [Nat.choose_zero_right,Nat.choose_succ_succ,Nat.cast_add,add_smul,
    Finset.sum_add_distrib]
  abel

variable [KunB] [Nonempty α] [Nonempty β]

lemma expansion {i : ℤ} (hi : 0 ≤ i) (j : ℕ) (e : i+2*j=d) :
    cup s e (pb s i (SFT.fst _ _) (p.hp α i))
      (pb s _ (sg k α β) (p.hp _ (2*j))) =
    ∑ a ∈ Finset.range (j+1), (j.choose a : ℂ) • p.mix α β d a := by
  induction j generalizing d with
  | zero =>
    rw [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_smul, ← p.mix_eq α β 0 e]
    congr 1
    change pb s 0 _ (p.hp _ 0) = pb s 0 _ (p.hp _ 0)
    rw [p.zero,p.zero,pb_scalarOne,pb_scalarOne]
  | succ j ih =>
    rw [p.next (α × β) (show 0 ≤ (2*j : ℤ) by omega) (by omega), pb_cup,
      ← cup_assoc s (show i+2*j=d-2 by omega) _ (sub_add_cancel ..), ih, p.sg_two α β,
      map_sum, LinearMap.sum_apply, ← pascal]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [map_smul,LinearMap.smul_apply,map_add,p.mix_left α β a (by omega),p.mix_right α β]

lemma expansion_fin {i : ℤ} (hi : 0 ≤ i) (j : ℕ) (e : i+2*j=d) {r : ℕ} (hr : r = Nat.card β) :
    cup s e (pb s i (SFT.fst _ _) (p.hp α i))
      (pb s _ (sg k α β) (p.hp _ (2*j))) =
    ∑ a : Fin r, (j.choose a : ℂ) • p.mix α β d a := by
  rw [p.expansion α β hi, Fin.sum_univ_eq_sum_range
    (fun a => (j.choose a : ℂ) • p.mix α β d a)]
  rcases le_total (j+1) r with h|h
  · refine Finset.sum_subset (Finset.range_mono h) (fun a _ ha => ?_)
    rw [Finset.mem_range] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_smul]
  · symm
    refine Finset.sum_subset (Finset.range_mono h) (fun a _ ha => ?_)
    rw [Finset.mem_range] at ha
    rw [p.mix_high _ _ _ _ (by omega),smul_zero]

end HP

variable (k α β) in
def sgMap : PS k α ⊗ PS k β ⟶ PS k (α × β) :=
  (μiso _ _).hom ≫ singleMap (sg k α β)

variable (k α β) in
def graphMap : PS k α ⊗ PS k β ⟶ PS k α ⊗ PS k (α × β) :=
  (μiso _ _).hom ≫ singleMap (SFT.pair (SFT.fst _ _) (sg k α β)) ≫ (μiso _ _).inv

namespace HP

variable {s : k →+* ℂ} (p : HP s) (α β) [KunB] [Nonempty α] [Nonempty β]
variable {d i : ℤ} {r : ℕ}

lemma expand_kun (hi : 0 ≤ i) (j : ℕ) (e : i+2*j=d) (hr : r = Nat.card β) :
    res s d (μiso _ _).hom (cup s e (pb s i (SFT.fst _ _) (p.hp α i))
      (pb s _ (sg k α β) (p.hp _ (2*j)))) =
      p.kun β (PS k α) r d (fun a => (j.choose a : ℂ) • p.hp α _) := by
  rw [p.expansion_fin α β hi j e hr,map_sum,kun_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,mix,prod_cross,map_smul,withHP_apply]

lemma sgMap_hp (j : ℕ) (hr : r = Nat.card β) :
    res s _ (sgMap k α β) (p.hp _ (2*j)) =
      p.kun β (PS k α) r _ (fun a => (j.choose a : ℂ) • p.hp α _) := by
  rw [← p.expand_kun _ _ le_rfl j (zero_add _) hr,p.zero,pb_scalarOne,scalarOne_cup]
  exact res_comp ..

lemma graph_hp (hi : 0 ≤ i) (j : ℕ) (e : i+2*j=d) (hr : r = Nat.card β) :
    res s d (graphMap k α β) (p.withHP (α × β) e (p.hp α i)) =
      p.kun β (PS k α) r d (fun a => (j.choose a : ℂ) • p.hp α _) := by
  rw [← p.expand_kun α β hi j e hr,withHP_apply,graphMap,res_comp,res_comp,cross_prod]
  rw [← pb,pb_cup,pb_pb,pb_pb,SFT.pair_fst,SFT.pair_snd]

end HP

variable (s : k →+* ℂ) {γ : Type} [Fintype γ] [DecidableEq γ]
variable {A : BundleCell k}

def IsProbe (baseMap : ground A ⟶ PS k α) (g : PS k α ⊗ PS k β ⟶ PS k α ⊗ PS k γ) : Prop :=
  ∃ (C : BundleCell k) (f : C ⟶ A) (b : C ⟶ trivialize γ (PS k α))
    (q : project C ⟶ PS k α ⊗ PS k β),
    groundMap f ≫ baseMap = groundMap b ≫ (groundPlain γ _).hom ∧
    projectMap b ≫ (plainFrame γ _).hom = q ≫ g ∧
    (∀ i, Injective (res s i q))

namespace HP

variable {s} (p : HP s) [KunB] {d r : ℕ}

def Relation (baseMap : ground A ⟶ PS k α) (d : ℕ) (c : Fin r → ℂ) : Prop :=
  p.phi (sub_add_cancel (2*d : ℤ) (2*d)) (res s _ baseMap (p.hp α _)) =
    ∑ j, c j • p.phi (sub_add_cancel (2*d : ℤ) (2*j.val)) (res s _ baseMap (p.hp α _))

variable {baseMap : ground A ⟶ PS k α} {c : Fin r → ℂ}

lemma relation_intro
    (eqn : p.phi (zero_add (2*d : ℤ)) (res s _ baseMap (p.hp α 0)) =
      ∑ j, c j • p.phi (sub_add_cancel (2*d : ℤ) (2*j.val)) (res s _ baseMap (p.hp α _))) :
    p.Relation baseMap d c := by
  have aux (i : ℤ) (e : i+2*d=2*d) :
      p.phi e (res s _ baseMap (p.hp α i)) =
      p.phi (zero_add _) (res s _ baseMap (p.hp α 0)) := by
    obtain rfl : i = 0 := by omega
    rfl
  exact (aux ..).trans eqn

def Values (c : Fin r → ℂ) (d : ℕ) (F : ℕ → ℂ) : Prop :=
  F d = ∑ j, c j * F j.val

lemma test_probe (rel : p.Relation baseMap d c)
    {g : PS k α ⊗ PS k β ⟶ PS k α ⊗ PS k γ}
    (probe : IsProbe s baseMap g)
    (rd : r ≤ d) (big : d < Nat.card α)
    (F : ℕ → ℕ → ℂ)
    (expand : ∀ j : ℕ, j ≤ d →
      res s (2*d) g (p.withHP γ (sub_add_cancel (2*d : ℤ) (2*j)) (p.hp α _)) =
      p.kun β _ (Nat.card β) _ (fun a => F a j • p.hp α _))
    (a : ℕ) (small : a < Nat.card β) (ad : a ≤ d) :
    Values c d (F a) := by
  obtain ⟨C,f,b,q,ef,eb,inj⟩ := probe
  let fl (j : ℕ) : Floors s (PS k α) (Nat.card β) (2*d) :=
    fun a => F a j • p.hp α _
  have aux (j : ℕ) (hj : j ≤ d) :
      res s _ q (p.kun β _ _ _ (fl j)) =
      resP s _ f (p.phi (sub_add_cancel (2*d : ℤ) (2*j)) (res s _ baseMap (p.hp α _))) := by
    rw [phi_nat,resG,← res_comp,ef,res_comp,← resG,← phi_nat,
      phi_plain,plainHP_apply,resP,← res_comp,eb,res_comp,expand _ hj]
  have eqn : fl d = ∑ j, c j • fl j.val := by
    apply p.kun_injective (ι := β) le_rfl
    apply inj
    unfold Relation at rel
    rw [map_sum,map_sum,aux d le_rfl,rel,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,map_smul,aux j (by omega)]
  have ne : p.hp α (2*d-2*a) ≠ 0 :=
    (p.ne _ _).mpr ⟨by omega, ⟨(d:ℤ)-a,by omega⟩, by omega⟩
  apply smul_left_injective ℂ ne
  have z := congrFun eqn ⟨a,small⟩
  simpa only [fl,Finset.sum_apply,Pi.smul_apply,Finset.sum_smul,mul_smul] using z

lemma test_vanishing (rel : p.Relation baseMap d c)
    (probe : IsProbe s baseMap (𝟙 (PS k α ⊗ PS k γ)))
    (rd : r ≤ d) (big : d < Nat.card α)
    (a : Fin r) (small : a.val < Nat.card γ) : c a = 0 := by
  have val := p.test_probe rel probe rd big
    (fun t j => if t = j then 1 else 0) ?_ a.val small (by omega)
  · unfold Values at val
    simpa [show a.val ≠ d by omega, Fin.val_inj] using val.symm
  intro j _
  rw [res_id, kun_apply]
  by_cases js : j < Nat.card γ
  · rw [Finset.sum_eq_single (⟨j, js⟩ : Fin _)]
    · rw [ite_eq_left rfl,one_smul]
    · intro t _ ne
      rw [ite_eq_right (fun h => ne (Fin.ext h)),zero_smul,map_zero]
    · simp
  · rw [withHP_apply,p.hp_zero (ι := γ) ((slot_even ..).not.mpr js),map_zero]
    symm
    exact Finset.sum_eq_zero fun t _ => by rw [ite_eq_right (by omega),zero_smul,map_zero]

end HP

namespace HP
variable {r d : ℕ} {c : Fin r → ℂ}

lemma Values.minus {F G K : ℕ → ℂ} (f : Values c d F) (g : Values c d G)
    {m : ℕ} (low : ∀ j : Fin r, j.val < m → c j = 0)
    (md : m ≤ d) (h : ∀ i, m ≤ i → F i = G i + K i) :
    Values c d K := by
  apply add_left_cancel (a := G d)
  rw [← h d md,f,g,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : m ≤ j.val
  · rw [h j hj,mul_add]
  · rw [low _ (by omega),zero_mul,zero_mul,zero_mul,add_zero]

lemma values_shift {m t : ℕ} (low : ∀ j : Fin r, j.val < m → c j = 0)
    (md : m ≤ d) (eqns : ∀ a < t, Values c d (fun j => j.choose a))
    (u : ℕ) (um : u ≤ m) (a : ℕ) (small : a < t) :
    Values c d (fun j => (j-u).choose a) := by
  induction u generalizing a with
  | zero => simpa only [Nat.sub_zero] using eqns a small
  | succ u ih =>
    induction a with
    | zero => simpa only [Nat.choose_zero_right] using eqns 0 small
    | succ a ha =>
      apply (ih (by omega) (a+1) small).minus (ha (by omega)) low md
      intro i hi
      rw [show i-u=i-(u+1)+1 by omega, Nat.choose_succ_succ,Nat.cast_add]

lemma values_solve (pos : 0 < r)
    {m t n : ℕ} (cnt : m + t = r) (hd : d = n + (r-1)) (hn : 0 < n)
    (low : ∀ j : Fin r, j.val < m → c j = 0)
    (eqns : ∀ a < t, Values c d (fun j => j.choose a)) :
    c (tip pos) = Nat.multichoose t n := by
  rw [Nat.multichoose_eq]
  by_cases zero : t = 0
  · rw [low _ (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have val := values_shift low (by omega) eqns m le_rfl (t-1) (by omega)
  simp only [Values] at val
  rw [Finset.sum_eq_single (tip pos)] at val
  · rw [show (tip pos).val - m = t-1 by simp [tip]; omega,
      Nat.choose_self, Nat.cast_one, mul_one] at val
    rw [← val, show t-1 = (d-m) - n by omega, Nat.choose_symm (by omega),
      show d-m=t+n-1 by omega]
  · intro j _ ne
    have h : j.val ≠ r-1 := fun e => ne (Fin.ext e)
    by_cases l : j.val < m
    · rw [low _ l,zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
  · simp

end HP

namespace HP
variable {s} [KunB] (p : HP s)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L : LineCell k}

/-- Check the test on a large enough space by realizing the two probes. -/
theorem lineFormula_probes {α : Type} [Fintype α] [DecidableEq α]
    (pos : 0 < Fintype.card ι) (t : Finset ι) (n : ℕ) (hn : 0 < n)
    (big : n + (Fintype.card ι - 1) < Nat.card α)
    (q : unsm (under L) ⟶ PS k α)
    (full : ∀ i, Surjective (res s i q))
    (constant : IsProbe s (floorMap t q) (𝟙 (PS k α ⊗ PS k ↥(tᶜ))))
    (graph : IsProbe s (floorMap t q) (graphMap k α ↥t)) :
    p.LineFormula pos t n q := by
  let d := n + (Fintype.card ι - 1)
  apply p.lineFormula_of_relations _ _ _ _ full d rfl
  intro c eqn
  have rel := p.relation_intro (baseMap := floorMap t q) eqn
  have rd : Fintype.card ι ≤ d := by unfold d; omega
  have cnt : Nat.card ↥(tᶜ) + t.card = Fintype.card ι := by
    simp [Nat.card_eq_fintype_card, Nat.sub_add_cancel t.card_le_univ]
  apply values_solve pos cnt (show d = _ from rfl) hn
    (p.test_vanishing rel constant rd big)
  intro a ha
  have small : a < Nat.card ↥t := by simpa using ha
  have : Nonempty α := Nat.card_pos_iff.mp (by omega) |>.1
  have : Nonempty ↥t := Nat.card_pos_iff.mp (by omega) |>.1
  exact p.test_probe rel graph rd big (fun i j => j.choose i)
    (fun j hj => p.graph_hp _ _ (by omega) _ _ rfl) a small (by omega)

end HP

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

/-! ## Chart calculations -/

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry PSpace Function LB Matrix

variable {k : Type} [Field k] {α β : Type} [Fintype α] [Fintype β]
variable {X Y : SchFT k}

abbrev rawTop (S : Scheme.{0}) := S.toSpecΓ.spCoord

lemma rawTop_inj (S : Scheme.{0}) : Injective (rawTop S) := fun _ _ h =>
  S.germOs_ext fun x _ => by rw [← Scheme.Hom.spCoord_toSpecΓ,
    ← Scheme.Hom.spCoord_toSpecΓ]; exact congrFun h x

lemma rawTop_pull {S T : Scheme.{0}} (f : S ⟶ T) (a) :
    f.rawMap (rawTop T a) = rawTop S (f.appTop a) := by
  funext x
  simp only [rawTop,Scheme.Hom.spCoord_toSpecΓ,Scheme.Hom.rawMap_apply]
  exact f.mapOs_germOs ⊤ x trivial a

structure Tile (α : Type) [Fintype α] (X : SchFT k) where
  pt : X ⟶ projSp k α
  vec : α → funcs X
  pivot : ∃ i, vec i = 1
  coords : HasCoords (absProj pt) (fun i => rawTop X.X (vec i))

lemma chart_tile (f : X ⟶ projSp k α) (i : α)
    (h : ⊤ ≤ absProj f ⁻¹ᵁ chart i) :
    ∃ t : Tile α X, t.pt = f := by
  let v (j) := (absProj f).appLE _ _ h (ratio i j)
  have hi : v i = 1 := by unfold v; rw [ratio_self,map_one]
  refine ⟨⟨f,v,⟨i,hi⟩,HasCoords.of_mul_appLE_ratio i h ?_ ?_⟩,rfl⟩
  · rw [hi,map_one]; exact isUnit_one
  · intro j _ x
    rw [hi,map_one,Pi.one_apply,one_mul]
    exact (Scheme.Hom.spCoord_toSpecΓ ..).symm

namespace Tile

def pull (t : Tile α Y) (f : X ⟶ Y) : Tile α X where
  pt := f ≫ t.pt
  vec i := funMap f (t.vec i)
  pivot := t.pivot.imp (fun i h => by rw [h,map_one])
  coords := by
    have c := t.coords.comp f.hom
    simp only [rawTop_pull] at c
    rw [absProj,SFT.comp_hom,Category.assoc]
    exact c

def push (t : Tile α X) (e : α ↪ β) : Tile β X where
  pt := t.pt ≫ relEmb _ e
  vec := embMat _ e *ᵥ t.vec
  pivot := by obtain ⟨i,h⟩ := t.pivot; exact ⟨e i, by rw [embMat_mulVec_at,h]⟩
  coords := by
    rw [absProj,SFT.comp_hom,Category.assoc]
    apply ((coords_emb e).comp t.pt.hom).scale_of t.coords.unit
    intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      erw [embMat_mulVec_at,embMat_mulVec_at]
      erw [rawMap_relX t.pt.hom i]
      exact t.coords.unit_mul i
    · erw [embMat_mulVec_out _ _ h, embMat_mulVec_out _ _ h,map_zero,map_zero,mul_zero]

lemma ratio (u v : Tile α X) (h : u.pt = v.pt) :
    ∃ c : (funcs X)ˣ, ∀ i, v.vec i * (c : funcs X) = u.vec i := by
  have c := u.coords
  rw [h] at c
  have cr i j : v.vec i * u.vec j = v.vec j * u.vec i :=
    rawTop_inj X.X (by rw [map_mul,map_mul]; exact v.coords.cross c i j)
  obtain ⟨i,hi⟩ := u.pivot
  obtain ⟨j,hj⟩ := v.pivot
  have e : v.vec i * u.vec j = 1 := by rw [cr,hj,hi,one_mul]
  exact ⟨⟨u.vec j,v.vec i, (mul_comm ..).trans e,e⟩,
    fun b => (cr b j).trans (by rw [hj,one_mul])⟩

lemma ratio_push (u : Tile α X) (v : Tile β Y) (f : X ⟶ Y) (e : α ↪ β)
    (h : f ≫ v.pt = u.pt ≫ relEmb _ e) :
    ∃ c : (funcs X)ˣ, ∀ i, funMap f (v.vec (e i)) * (c : funcs X) = u.vec i := by
  obtain ⟨c,hc⟩ := ratio (u.push e) (v.pull f) h.symm
  exact ⟨c,fun i => (hc (e i)).trans (embMat_mulVec_at ..)⟩

lemma ratio_unique (u : Tile α X) (v : α → funcs X) (a b : funcs X)
    (ha : ∀ i, v i * a = u.vec i) (hb : ∀ i, v i * b = u.vec i) : a = b := by
  obtain ⟨i,h⟩ := u.pivot
  calc
    a = (v i * b) * a := by rw [hb,h,one_mul]
    _ = b := by rw [mul_right_comm,ha,h,one_mul]

end Tile

lemma emb_chart (e : α ↪ β) (i : α) (x : (projSp k α).X) :
    (relSnd β (Sp k)) ((relEmb (Sp k) e).hom x) ∈ chart (e i) ↔
      relSnd α (Sp k) x ∈ chart i := by
  have h := (coords_emb e).mem_chart (e i) x
  erw [embMat_mulVec_at] at h
  exact h.trans ((hasCoords_relX _).mem_chart i x).symm

variable [DecidableEq β]

set_option backward.isDefEq.respectTransparency false in
lemma relMat_scalar {S : Scheme.{0}} (c : Γ(S, ⊤))
    (inj : MatInj (diagonal (fun _ : β => c))) :
    relMat (diagonal (fun _ : β => c)) inj = 𝟙 _ := by
  apply rel_ext
  rw [SFT.id_hom, Category.id_comp]
  refine ((hasCoords_relMat ..).eq_iff_cross (hasCoords_relX _)).mpr ?_
  intro i j
  simp [mulVec, dotProduct, diagonal_apply, apply_ite]
  let u : β → (rel β S).X.Raw := relX S
  let a : (rel β S).X.Raw := rawTop (rel β S).X ((rel β S).π.appTop c)
  exact mul_right_comm a (u i) (u j)

lemma proj_scalar
    {f : (plain k β).obj X ⟶ (plain k β).obj Y} (c : funcs X)
    (hm : f.mat = diagonal (fun _ : β => c)) :
    (proj k).map f = (proj k).map ((plain k β).map f.base) := by
  have r : relMat f.mat f.inj = 𝟙 _ := by
    suffices ∀ inj, relMat f.mat inj = 𝟙 _ from this f.inj
    rw [hm]
    intro; exact relMat_scalar c _
  apply SFT.Hom.ext
  rw [proj_map_hom,proj_map_hom,r]
  congr 2
  exact (relMat_one (ι := β)).symm

namespace Tile

variable (t : Tile α X) (β)

def matrix : Matrix (α × β) β (funcs X) :=
  of fun i j => if i.2 = j then t.vec i.1 else 0

lemma split : MatInj (t.matrix β) := by
  classical
  obtain ⟨a,h⟩ := t.pivot
  refine MatInj.of_left (of fun i j => if j = (a,i) then 1 else 0) ?_
  ext i j
  rw [mul_apply,Finset.sum_eq_single (a,i)]
  · simp [matrix,h,Matrix.one_apply]
  · intro _ _ ne; rw [of_apply,ite_eq_right ne,zero_mul]
  · simp

variable [DecidableEq α]

def lift : (plain k β).obj X ⟶ (plain k (α × β)).obj X :=
  ⟨𝟙 X,t.matrix β,t.split β⟩

lemma lift_comm (u : Tile α Y)
    (f : (plain k β).obj X ⟶ (plain k β).obj Y) (c : funcs X)
    (hm : f.mat = diagonal (fun _ : β => c))
    (h : ∀ i, funMap (show X ⟶ Y from f.base) (u.vec i) * c = t.vec i) :
    f ≫ u.lift β = t.lift β ≫ (plain k _).map f.base := by
  refine Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  rw [comp_mat,comp_mat,plain_map_mat,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul,hm]
  change (u.matrix β).map (funMap (show X ⟶ Y from f.base)) * diagonal (fun _ : β => c) = t.matrix β
  ext i j
  rw [mul_diagonal]
  simp only [matrix,map_apply,of_apply]
  split
  · exact h _
  · rw [map_zero,zero_mul]

variable (X) in
abbrev frameHom : (proj k).obj ((plain k β).obj X) ⟶ X.prod (projSp k β) :=
  (frame _).hom

variable (X) in
@[reassoc] lemma fst :
    (frameHom β X).hom ≫ (SFT.fst ..).hom = (rel β X.X).π :=
  frame_fst _

variable (X) in
lemma snd : absProj (frameHom β X ≫ SFT.snd _ _) = relSnd β X.X := by
  have h : (frameHom β X).hom ≫ (SFT.snd ..).hom = (relCart β X.π).hom := frame_snd _
  rw [absProj,SFT.comp_hom,h,relCart_snd]

lemma lift_fst :
    ((proj k).map (t.lift β)).hom ≫ (rel (α × β) X.X).π = (rel β X.X).π :=
  (proj_map_base (t.lift β)).trans (Category.comp_id _)

lemma lift_snd :
    ((proj k).map (t.lift β)).hom ≫ relSnd (α × β) X.X =
    (relMat (t.matrix β) (t.split β)).hom ≫ relSnd _ _ := by
  rw [proj_map_hom, Category.assoc]
  change (relMat (t.matrix β) (t.split β)).hom ≫
    (relCart (α × β) (𝟙 X.X)).hom ≫ _ = _
  rw [relCart_snd]

set_option backward.isDefEq.respectTransparency false in
lemma frame_lift :
    (proj k).map (t.lift β) ≫ frameHom (α × β) X ≫ SFT.prodMap t.pt (𝟙 _) =
      frameHom β X ≫ SFT.prodMap t.pt (𝟙 _) ≫
        SFT.pair (SFT.fst _ _) (sg k α β) := by
  apply SFT.prod_ext
  · simp only [Category.assoc,SFT.pair_fst,SFT.prodMap_fst]
    apply SFT.Hom.ext
    simp only [SFT.comp_hom,fst_assoc]
    rw [← Category.assoc,lift_fst]
  simp only [Category.assoc,SFT.pair_snd,SFT.prodMap_snd,Category.comp_id]
  rw [← Category.assoc (frameHom β X), show frameHom β X ≫ SFT.prodMap t.pt (𝟙 _) =
      SFT.pair (frameHom β X ≫ SFT.fst _ _ ≫ t.pt) (frameHom β X ≫ SFT.snd _ _) from
      SFT.prod_ext (by simp) (by simp)]
  apply rel_ext
  rw [SFT.comp_hom,Category.assoc,← absProj,snd,lift_snd]
  refine (hasCoords_relMat ..).unique ?_
  have h1 := t.coords.comp (rel β X.X).π
  simp only [rawTop_pull] at h1
  rw [absProj,← fst_assoc, ← Category.assoc (SFT.fst ..).hom,
    ← SFT.comp_hom,← Category.assoc, ← SFT.comp_hom, ← absProj] at h1
  have h2 : HasCoords (absProj (frameHom β X ≫ SFT.snd _ _)) (relX X.X) := by
    rw [snd]; exact hasCoords_relX _
  convert! coords_sg h1 h2 using 1
  funext i
  simp [mulVec, dotProduct, matrix, apply_ite, rawTop]

end Tile

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
