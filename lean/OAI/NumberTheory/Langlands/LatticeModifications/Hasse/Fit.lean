module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Columns

import OAI.NumberTheory.Langlands.HasRankExact

/-! # Frames adapted just to the underlying flag -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig

variable {b n : ℕ} (s : Sig b n)

instance (a : s.Jump) (i) : Decidable (s.In a i) := by unfold In; infer_instance

lemma exists_in (i : Fin n) : ∃ a, s.In a i := by
  let F := Finset.univ.filter fun j => i.val < s.rank j
  have h : F.Nonempty := ⟨⊤,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have ha := (Finset.mem_filter.mp (F.min'_mem h)).2
  let a : s.Jump := ⟨_,show 0 < s.rank (F.min' h) from (Nat.zero_le _).trans_lt ha⟩
  refine ⟨a, ?_, ha⟩
  by_contra! w
  exact a.lt.not_ge (F.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩))

def idx (i : Fin n) := (s.exists_in i).choose

lemma in_idx (i) : s.In (s.idx i) i := (s.exists_in i).choose_spec

variable {s} {a : s.Jump} {i : Fin n}

lemma In.lt (h : s.In a i) (d : s.State) : i.val < s.rank d ↔ a.hi ≤ d := by
  constructor
  · intro hi
    by_contra! w
    exact hi.not_ge (h.1.trans' (Jump.le_lo w))
  · exact fun w => h.2.trans_le w

lemma In.idx_eq (h : s.In a i) : s.idx i = a :=
  Jump.ext (le_antisymm (((s.in_idx i).lt _).mp h.2) ((h.lt _).mp (s.in_idx i).2))

abbrev Jump.Block (a : s.Jump) := {i // s.In a i}

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}


def Fit (g : x.Graph s) (f : MatUnit n A) : Prop :=
  ∀ d i, i.val < s.rank d → column p f i ∈ (g.R d).sub

variable {g : x.Graph s} {f : MatUnit n A}

lemma Fit.map (hf : Fit g f) (φ : A →+* B) : Fit (g.map φ) (MatUnit.map φ f) := by
  intro d i hi
  rw [column_map]
  exact vec_mem φ (hf d i hi)

lemma Ringing.fit (hf : Ringing g f) (h : s.Stable) : Fit g f :=
  fun _ i hi => Lat.le_def.mp (g.R_mono (((s.in_idx i).lt _).mp hi)) (hf h _ _ (s.in_idx i)).src

def coord (f : MatUnit n A) :
    (Lat.std p n A).sub →ₛₗ[constantCoeff (p:=p) (R:=A)] (Fin n → A) :=
  (MatUnit.aut f).symm.toLinearMap.comp res

def col (f : MatUnit n A) (i : Fin n) : (Lat.std p n A).sub :=
  ⟨column p f i,column_mem ..⟩

lemma coord_mul (f z : MatUnit n A) (i) :
    coord f (col (p:=p) (f*z) i) = col₀ z i := by
  apply (MatUnit.aut f).injective
  rw [← col_mul]
  exact ((MatUnit.aut f).apply_symm_apply _).trans (res_column ..)

lemma coord_col (f : MatUnit n A) (i) :
    coord f (col (p:=p) f i) = Pi.single i 1 := by
  simpa [col₀,Matrix.one_apply,Pi.single_apply,funext_iff] using coord_mul (p:=p) f 1 i


def changeStd (φ : A →+* B) (v : (Lat.std p n A).sub) : (Lat.std p n B).sub :=
  ⟨mapVec φ v, by rw [← map_std φ]; exact vec_mem φ v.property⟩

lemma std_change (hx : x.M = Lat.std p n A) (φ : A →+* B) :
    (x.map φ).M = Lat.std p n B :=
  congrArg (Lat.map φ) hx |>.trans (map_std φ)

lemma res_map (φ : A →+* B) (v : (Lat.std p n A).sub) :
    res (changeStd φ v) = φ ∘ res v := by
  obtain ⟨u,rfl⟩ := (stdEquiv p n A).surjective v
  rw [show changeStd φ _ = stdEquiv p n B (WittVector.map φ ∘ u) from
      Subtype.ext (funext fun _ => Ghost.map_witt ..), res_eq,res_eq]
  rfl

lemma coord_map (f : MatUnit n A) (φ : A →+* B) (v : (Lat.std p n A).sub) :
    coord (MatUnit.map φ f) (changeStd φ v) = φ ∘ coord f v := by
  apply (MatUnit.aut (MatUnit.map φ f)).injective
  simp [coord, MatUnit.aut_map,res_map]

namespace Graph
variable (g) (hx : x.M = Lat.std p n A) (f)

include hx in
lemma std_of {d v} (hv : v ∈ (g.R d).sub) : v ∈ (Lat.std p n A).sub := by
  rw [← hx]
  exact Lat.le_def.mp (g.R_le d) hv

local instance instRS : RingHomSurjective (constantCoeff (p:=p) (R:=A)) :=
  ⟨fun a => ⟨teichmuller p a,by simp⟩⟩


def bandMap (g : x.Graph s) (hx : x.M = Lat.std p n A) (f : MatUnit n A) (d) :
    (g.R d).sub →ₛₗ[constantCoeff (p:=p) (R:=A)] (Fin n → A) :=
  (coord f).comp (Submodule.inclusion (fun _ hv => g.std_of hx hv))

def band (g : x.Graph s) (hx : x.M = Lat.std p n A) (f : MatUnit n A) (d) :=
  (g.bandMap hx f d).range

lemma coord_zero (f : MatUnit n A) (v : (Lat.std p n A).sub) :
    coord f v = 0 ↔ v.val ∈ (shrinkBy 1 (Lat.std p n A)).sub :=
  ((MatUnit.aut f).symm.map_eq_zero_iff).trans (res_zero _)

lemma band_rank (d) : HasRank A (g.band hx f d) (s.rank d) := by
  refine (g.R_step d).hasRank.equiv (stepQuotEquiv (leg_p p A)
    (g.bandMap hx f d).rangeRestrict (LinearMap.surjective_rangeRestrict _) ?_)
  intro v
  rw [Subtype.ext_iff]
  rw [hx]
  exact coord_zero f ⟨v,g.std_of hx v.property⟩

lemma band_mem (d) (v : (Lat.std p n A).sub) :
    coord f v ∈ g.band hx f d ↔ v.val ∈ (g.R d).sub := by
  refine ⟨?_, fun hv => ⟨⟨v,hv⟩,rfl⟩⟩
  rintro ⟨w,e⟩
  let w' : (Lat.std p n A).sub := ⟨w,g.std_of hx w.property⟩
  have k := (coord_zero f (v-w')).mp (by rw [_root_.map_sub]; exact sub_eq_zero.mpr e.symm)

  change v.val - w.val ∈ _ at k
  have l := g.le_R d
  rw [hx] at l
  exact (Submodule.sub_mem_iff_left _ w.property).mp (Lat.le_def.mp l k)

end Graph

private lemma initial_sub {W : Submodule A (Fin n → A)} {r : ℕ} (hr : r ≤ n)
    (hw : HasRank A W r) (he : ∀ i : Fin n, i.val < r → Pi.single i 1 ∈ W)
    (v : Fin n → A) :
    v ∈ W ↔ ∀ i : Fin n, r ≤ i.val → v i = 0 := by
  have extn (y : Fin r → A) :
      (fun i : Fin n => if h : i.val < r then y ⟨i,h⟩ else 0) ∈ W := by
    generalize hz : (fun i : Fin n => if h : i.val < r then y ⟨i,h⟩ else 0) = z
    rw [show z = ∑ i : Fin n, z i • Pi.single i (1 : A) by ext; simp [Pi.single_apply]]
    apply W.sum_mem
    intro i _
    by_cases h : i.val < r
    · exact W.smul_mem _ (he i h)
    · simp [← hz,h]
  let proj : W →ₗ[A] (Fin r → A) := {
    toFun := fun x i => x.val (i.castLE hr)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have round (y) : proj ⟨_,extn y⟩ = y := by ext; simp [proj]
  have hinj := hw.injective_of_surjective (by simpa using HasRank.pi A (Fin r)) (f:=proj)
    (fun y => ⟨_,round y⟩)

  constructor
  · intro hv i hi
    have e := hinj (round (proj ⟨v,hv⟩))
    simpa [hi.not_gt] using congrFun (congrArg Subtype.val e.symm) i
  · intro hv
    convert extn (v ∘ Fin.castLE hr) using 1
    ext i
    by_cases h : i.val < r
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]; exact hv i (not_lt.mp h)

lemma Fit.criterion (hf : Fit g f) (hx : x.M = Lat.std p n A) (d)
    (v : (Lat.std p n A).sub) :
    v.val ∈ (g.R d).sub ↔ ∀ i : Fin n, s.rank d ≤ i.val → coord f v i = 0 := by
  rw [← g.band_mem f hx]
  apply initial_sub (s.rank_le _) (g.band_rank f hx d)
  intro i hi
  rw [← coord_col (p:=p) f i, g.band_mem]
  exact hf _ _ hi

lemma Fit.mul (hf : Fit g f) (hx : x.M = Lat.std p n A) (z) :
    Fit g (f*z) ↔ s.Upper z := by
  constructor
  · intro ha d i j hj hi
    have h := (hf.criterion hx d (col (f*z) j)).mp (ha _ _ hj) i hi
    rw [coord_mul] at h
    exact h
  · intro hz d j hj
    refine (hf.criterion hx d (col _ j)).mpr ?_
    intro i hi
    rw [coord_mul]
    exact hz d i j hj hi

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
