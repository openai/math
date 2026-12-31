module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Swivel

/-!
# Pivots and prefix matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

abbrev part (i : Bool) : List S.Leg := a.arr.part a.active i

lemma part_pos (i) : 0 < (a.part i).length := by
  classical
  obtain ⟨e⟩ := S.emb_nonempty
  let s : Step S.n S.Emb := ⟨e, true, 1, by decide, le_trans (by decide) S.hn⟩
  apply List.length_pos_of_ne_nil
  intro h
  have k : ((a.part i).map a.arr.step).count s = a.copies e := (a.blocks i).count s rfl
  simp [h] at k
  exact (a.pos e).ne' k.symm

lemma length_word :
    a.profile.word.length = (a.part true).length + (a.part false).length :=
  a.arr.length_profile.trans <|
    (congrArg List.length a.grouped).trans List.length_append

def pivot : a.profile.Vertex :=
  ⟨(a.part true).length, by rw [a.length_word]; omega⟩

def lo : Bool → a.profile.Vertex
  | true => 0
  | false => a.pivot

def hi : Bool → a.profile.Vertex
  | true => a.pivot
  | false => Fin.last _

lemma lo_lt (i) : a.lo i < a.hi i := by
  cases i
  · show (a.part true).length < a.profile.word.length
    rw [a.length_word]
    exact Nat.lt_add_of_pos_right (a.part_pos _)
  · exact a.part_pos true

def block (r : a.profile.Leg) : Bool := a.active (a.arr.legEquiv r)

lemma block_iff (i) (r : a.profile.Leg) :
    a.block r = i ↔ a.lo i ≤ r.castSucc ∧ r.succ ≤ a.hi i := by
  have h : r.val < (a.part true ++ a.part false).length :=
    ((a.length_word.trans List.length_append.symm) ▸ r.isLt : _)
  have e : a.arr.legEquiv r = (a.part true ++ a.part false)[r.val] := by
    let N := r.val
    have hr : N < a.arr.order.length := lt_of_lt_of_eq r.isLt a.arr.length_profile
    exact (show ∀ (l m : List S.Leg) (h₁ : N < l.length) (h₂ : N < m.length),
      l = m → l[N] = m[N] from by rintro _ _ _ _ rfl; rfl) _ _ hr h a.grouped
  rw [block,e,List.getElem_append]
  split
  · rw [(a.arr.mem_part a.active true _).mp (List.getElem_mem ..)]
    cases i <;> simp [lo,hi,Fin.le_def,pivot] <;> omega
  · rw [(a.arr.mem_part a.active false _).mp (List.getElem_mem ..)]
    cases i <;> simp [lo,hi,Fin.le_def,pivot] <;> omega

def On (i : Bool) (v : a.profile.Vertex) : Prop := a.lo i ≤ v ∧ v ≤ a.hi i

lemma on_lo (i) : a.On i (a.lo i) := ⟨le_rfl, (a.lo_lt i).le⟩
lemma on_hi (i) : a.On i (a.hi i) := ⟨(a.lo_lt i).le, le_rfl⟩

lemma on_cast {i r} (e : a.block r = i) : a.On i r.castSucc := by
  rw [block_iff] at e
  simp only [On, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega

lemma on_succ {i r} (e : a.block r = i) : a.On i r.succ := by
  rw [block_iff] at e
  simp only [On, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega

lemma block_ind {i} {P : a.profile.Vertex → Prop} (base : P (a.lo i))
    (step : ∀ r, a.block r = i → P r.castSucc → P r.succ)
    {v} (h : a.On i v) : P v := by
  induction v using Fin.induction with
  | zero => rwa [← le_antisymm h.1 (Fin.zero_le _)]
  | succ r ih =>
    rcases h.1.eq_or_lt with e|lt
    · rwa [← e]
    have er : a.block r = i := (a.block_iff ..).mpr
      ⟨(Nat.le_of_lt_succ lt : (a.lo i).val ≤ r.val), h.2⟩
    exact step r er (ih (a.on_cast er))

lemma block_rev {i} {P : a.profile.Vertex → Prop} (base : P (a.hi i))
    (step : ∀ r, a.block r = i → P r.succ → P r.castSucc)
    {v} (h : a.On i v) : P v := by
  induction v using Fin.reverseInduction with
  | last => rwa [le_antisymm h.2 (Fin.le_last _)]
  | cast r ih =>
    rcases h.2.eq_or_lt with e|lt
    · rwa [e]
    have er : a.block r = i := (a.block_iff ..).mpr ⟨h.1, lt⟩
    exact step r er (ih (a.on_succ er))

abbrev step (r : a.profile.Leg) : Step S.n S.Emb := a.profile.step (.inl r)
lemma rank (r) : (a.step r).rank = 1 := by
  change (a.profile.word.get r).rank = 1
  rw [a.arr.word_get]
  exact a.arr.rank_one _

def slice (i : Bool) (v : a.profile.Vertex) : Finset a.profile.Leg :=
  Finset.univ.filter fun r => a.block r = i ∧ r.succ ≤ v

lemma mem_slice (i v r) : r ∈ a.slice i v ↔ a.block r = i ∧ r.succ ≤ v := by simp [slice]

lemma slice_lo (i) : a.slice i (a.lo i) = ∅ := by
  ext r
  rw [mem_slice,block_iff]
  constructor
  · rintro ⟨⟨h,_⟩,k⟩
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega
  · simp

lemma slice_succ {i r} (e : a.block r = i) :
    a.slice i r.succ = insert r (a.slice i r.castSucc) := by
  ext s
  by_cases h : s = r
  · simp [h,mem_slice,e]
  · simp only [mem_slice, Fin.le_def, Fin.val_succ, Finset.mem_insert, Fin.val_castSucc]
    rw [or_iff_right h]
    have : s.val ≠ r.val := fun e => h (Fin.ext e)
    exact and_congr_right fun _ => by omega

lemma slice_hi (i) :
    a.slice i (a.hi i) = Finset.univ.filter (fun r => a.block r = i) := by
  ext r
  simp [mem_slice, block_iff]

def mu (i : Bool) : Cochar S.n S.Emb :=
  if i then Step.blockMu S.n a.copies else -(Step.blockMu S.n a.copies)

lemma mu_not (i) : a.mu (!i) = -a.mu i := by cases i <;> simp [mu]

lemma mu_shift (i) : shift l.perm (a.mu i) = a.mu i := by
  unfold mu; split <;> simp [Step.shift_blockMu _ _ _ a.invariant]

lemma mu_apply (i e j) :
    a.mu i e j = a.copies e * (std S.n i).wt j := mu_wt ..

def weight (i : Bool) (v : a.profile.Vertex) : Cochar S.n S.Emb :=
  ∑ r ∈ a.slice i v, (a.step r).eta i

set_option backward.isDefEq.respectTransparency.types false in
lemma weight_hi (i) : a.weight i (a.hi i) = a.mu i := by
  rw [weight,slice_hi]
  change _ = (if i then _ else _)
  rw [← a.blocks.part_sum i, ← List.sum_toFinset _ (a.arr.part_nodup ..)]
  apply Finset.sum_equiv a.arr.legEquiv
  · simp [a.arr.mem_part,block]
  · intro r hr
    have eq := (Finset.mem_filter.mp hr).2
    change (a.profile.word.get r).eta i = (a.arr.step _).eta (a.block r)
    rw [a.arr.word_get, eq]

variable {R T : Type} [CommRing R] [CommRing T]

def partVec (z : a.profile.Panel → Rˣ) (i : Bool) (v : a.profile.Vertex) :
    DVec S.n S.Emb Rˣ :=
  ∏ r ∈ a.slice i v, powv (z (.inl r)) ((a.step r).eta i)

/-- Prefix diagonal of block `i` through vertex `v`. -/
def pr (z : a.profile.Panel → Rˣ) (i : Bool) (v : a.profile.Vertex) :
    Gauge S.n S.Emb R := dg (a.partVec z i v)

/-- Full block diagonal. -/
abbrev bd (z : a.profile.Panel → Rˣ) (i : Bool) := a.pr z i (a.hi i)

lemma pr_const (z : a.profile.Panel → Rˣ) {i} {t : Rˣ}
    (h : ∀ r, a.block r = i → z (.inl r) = t) (v) :
    a.pr z i v = dg (powv t (a.weight i v)) := by
  rw [pr,partVec,weight,powv_sum]
  exact congrArg _ (Finset.prod_congr rfl fun r hr => by rw [h r ((a.mem_slice ..).mp hr).1])

lemma bd_const (z : a.profile.Panel → Rˣ) {i} {t : Rˣ}
    (h : ∀ r, a.block r = i → z (.inl r) = t) :
    a.bd z i = dg (powv t (a.mu i)) := by rw [bd,a.pr_const _ h,a.weight_hi]

lemma map_pr (f : R →+* T) (z : a.profile.Panel → Rˣ) (i v) :
    Gauge.map f (a.pr z i v) = a.pr (Units.map f.toMonoidHom ∘ z) i v := by
  rw [pr, map_dg, pr, partVec, map_prod]
  simp only [vmap_powv, Function.comp_apply, partVec]

lemma pr_lo (z : a.profile.Panel → Rˣ) (i) : a.pr z i (a.lo i) = 1 := by
  rw [pr,partVec,slice_lo,Finset.prod_empty,map_one]

lemma pr_succ (z : a.profile.Panel → Rˣ) {r i} (e : a.block r = i) :
    a.pr z i r.succ = a.pr z i r.castSucc * (a.step r).chord i (z (.inl r)) := by
  have : r ∉ a.slice i r.castSucc := by simp [mem_slice]
  rw [pr,partVec,slice_succ a e,Finset.prod_insert this,mul_comm,map_mul]
  rfl

lemma length_legs : Fintype.card a.profile.Leg = Fintype.card S.Leg :=
  Fintype.card_congr a.arr.legEquiv

lemma abs_weight (i v e j) : |a.weight i v e j| ≤ (Fintype.card S.Leg : ℤ) := by
  simp only [weight, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _r ∈ a.slice i v, (1:ℤ) := Finset.sum_le_sum fun r _ => by
      classical
      simp only [Step.eta]
      split_ifs <;> decide
    _ = (a.slice i v).card := by simp
    _ ≤ _ := by
      rw [← a.length_legs]
      exact_mod_cast Finset.card_le_univ _

lemma weight_mono (i v e) (r : (std S.n i).Root) :
    a.weight i v e r.j ≤ a.weight i v e r.i := by
  simp only [weight, Finset.sum_apply]
  apply Finset.sum_le_sum
  exact fun s _ => eta_root _ _ (a.rank s) ..
