module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Tour

import OAI.NumberTheory.Langlands.After

/-! # Adaptation criterion and gauge invariance -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}

open _root_.WittVector

def Ringing (g : x.Graph s) (f : MatUnit n A) : Prop :=
  ∀ (h : s.Stable) (a : s.Jump) (i), s.In a i →
      g.Tour h s.turns a (column p f i) (column p f i)

def Clear (x : Pair p D n A) (s : Sig b n) (f : MatUnit n A) : Prop :=
  ∀ (g : x.Graph s), g.Full → Ringing g f

def col₀ (f : MatUnit n A) (i : Fin n) (j : Fin n) : A := f.val j i

def stdLift (v : Fin n → A) : Fin n → WittVector p A :=
  fun j => teichmuller p (v j)

lemma column_eq (f : MatUnit n A) (i : Fin n) :
    column p f i = (stdEquiv p n A (stdLift (col₀ f i))).val := rfl

lemma column_mem (f : MatUnit n A) (i) :
    column p f i ∈ (Lat.std p n A).sub := (stdEquiv p n A _).property

lemma column_map (f : MatUnit n A) (i) (φ : A →+* B) :
    column p (MatUnit.map φ f) i = mapVec φ (column p f i) := by
  funext j
  simp [column,Ghost.map_witt]

lemma std_map (T : MatUnit n (Ghost p A)) (φ : A →+* B) :
    (std D T).map φ = std D (MatUnit.map (Ghost.map φ) T) :=
  Pair.ext (map_std φ) rfl


variable {T U : MatUnit n (Ghost p A)} {f : MatUnit n A}

lemma adapted_iff_clear :
    Adapted D s T f ↔
    ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      Clear ((std D T).map φ) s (MatUnit.map φ f) := by
  simp only [std_map]; rfl

lemma Adapted.pass (hf : Adapted D s T f) : Pass D s T f := by
  intro g hg h a i hi
  refine Graph.Tour.of_field hg (column_mem ..) (column_mem ..) ?_
  intro K _ _ _ φ
  rw [← column_map]
  exact adapted_iff_clear.mp hf φ _ (hg.mapped φ) _ _ _ hi

lemma Ringing.adapted {g : (std D T).Graph s} (hf : Ringing g f) (hg : g.Full) :
    Adapted D s T f := by
  apply adapted_iff_clear.mpr
  intro K _ _ _ φ z _ h a i hi
  rw [← (hg.mapped φ).eq z,column_map]
  exact (hf _ _ _ hi).map φ

lemma adapted_pass (hs : (std D T).HasSig s) : Adapted D s T f ↔ Pass D s T f :=
  ⟨Adapted.pass, fun hf => Ringing.adapted (hf _ hs.choose_spec) hs.choose_spec⟩


/-- Residue coordinates in a standard frame. -/
def res : (Lat.std p n A).sub →ₛₗ[constantCoeff (p:=p) (R:=A)] (Fin n → A) where
  toFun u := constantCoeff ∘ ((stdEquiv p n A).symm u)
  map_add' _ _ := by funext; rw [map_add]; exact map_add constantCoeff _ _
  map_smul' _ _ := by funext; rw [map_smul]; exact map_mul constantCoeff _ _

lemma res_eq (u) : res (stdEquiv p n A u) = constantCoeff ∘ u :=
  congrArg (fun x => constantCoeff ∘ x) (LinearEquiv.symm_apply_apply (stdEquiv p n A) u)

lemma res_lift (u : Fin n → A) : res (stdEquiv p n A (stdLift u)) = u := by
  rw [res_eq]; ext; simp [stdLift]

lemma res_column (f : MatUnit n A) (i) :
    res (p:=p) ⟨column p f i,column_mem ..⟩ = col₀ f i :=
  res_lift (p:=p) _

lemma res_zero (v : (Lat.std p n A).sub) :
    res v = 0 ↔ v.val ∈ (shrinkBy 1 (Lat.std p n A)).sub := by
  rw [shrink_def,mem_transport]
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := (stdEquiv p n A).surjective v
    rw [res_eq] at h
    choose w hw using fun i => ((leg_p p A).kernel _).mp (congrFun h i)
    refine ⟨_, (stdEquiv p n A w).property, ?_⟩
    rw [scale_one,show u = (p : WittVector p A) • w from funext hw,map_smul]
    rfl

  · rintro ⟨w,hw,e⟩
    rw [scale_one] at e
    have he : (p : WittVector p A) • (⟨w,hw⟩ : (Lat.std p n A).sub) = v :=
      Subtype.ext e
    rw [← he,LinearMap.map_smulₛₗ,map_natCast,ZeroCast.eq_zero,zero_smul]

omit [ZeroCast A p] [PerfectRing A p] in
lemma col_mul (f g : MatUnit n A) (i) : col₀ (f*g) i = MatUnit.aut f (col₀ g i) := by
  ext; rfl

lemma arrow_column (f : MatUnit n A) (g : MatUnit n (WittVector p A)) (i) :
    column p (MatUnit.map constantCoeff g * f) i -
        MatUnit.aut (MatUnit.map (algebraMap _ _) g) (column p f i)
      ∈ (shrinkBy 1 (Lat.std p n A)).sub := by
  let v := MatUnit.aut g (stdLift (col₀ f i))
  let w := stdLift (p:=p) (col₀ (MatUnit.map constantCoeff g * f) i)
  have e : MatUnit.aut (MatUnit.map (algebraMap _ _) g) (column p f i)
    = (stdEquiv p n A v).val :=
    MatUnit.aut_map _ _ _
  rw [e]
  apply (res_zero (stdEquiv p n A w - stdEquiv p n A v)).mp
  rw [_root_.map_sub,res_lift,res_eq,sub_eq_zero,col_mul]
  unfold v
  rw [← MatUnit.aut_map,← res_eq,res_lift]


lemma Ringing.arrow {z : (std D T).Graph s} (hz : Ringing z f)
    (g : MatUnit n (WittVector p A))
    (a : (std D T).Arrow (std D U) (MatUnit.map (algebraMap _ _) g)) :
    Ringing (a.moveGraph z) (MatUnit.map constantCoeff g * f) := by
  intro h j i hi
  exact ((hz _ _ _ hi).arrow a).congr
    (Lat.le_def.mp ((a.moveGraph z).le_R _) (arrow_column ..))
    (Lat.le_def.mp ((a.moveGraph z).le_R _) (arrow_column ..))

private lemma pass_arrow_field {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    {T U : MatUnit n (Ghost p K)} {f : MatUnit n K}
    (g : MatUnit n (WittVector p K))
    (a : (std D T).Arrow (std D U) (MatUnit.map (algebraMap _ _) g))
    (hf : Pass D s T f) :
    Pass D s U (MatUnit.map constantCoeff g * f) := by
  intro z hz
  obtain ⟨w,hw⟩ := a.move_hasSig (s:=s) |>.mpr ⟨_,hz⟩
  rw [hz.eq (a.moveGraph w)]
  exact Ringing.arrow (hf w hw) g a


lemma Adapted.arrow (hf : Adapted D s T f)
    (g : MatUnit n (WittVector p A))
    (a : (std D T).Arrow (std D U) (MatUnit.map (algebraMap _ _) g)) :
    Adapted D s U (MatUnit.map constantCoeff g * f) := by
  intro K _ _ _ φ
  let g' := MatUnit.map (WittVector.map φ) g
  have e : MatUnit.map constantCoeff g' =
      MatUnit.map φ (MatUnit.map constantCoeff g) := by
    apply Units.ext; ext; rfl
  have e' : MatUnit.map (algebraMap _ (Ghost p K)) g' =
      MatUnit.map (Ghost.map φ) (MatUnit.map (algebraMap _ _) g) := by
    apply Units.ext; ext i j : 1; exact (Ghost.map_witt φ (g.val i j)).symm
  rw [map_mul,← e]
  exact pass_arrow_field g' (by rw [e',← std_map,← std_map]; exact a.mapped φ) (hf φ)

lemma adapted_arrow (g : MatUnit n (WittVector p A))
    (a : (std D T).Arrow (std D U) (MatUnit.map (algebraMap _ _) g)) :
    Adapted D s T f ↔ Adapted D s U (MatUnit.map constantCoeff g * f) :=
  ⟨fun h => h.arrow g a, fun h => by
    intro K _ _ _ φ
    simpa using h.arrow g⁻¹ (U:=T) (by rw [map_inv]; exact a.rev) φ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
