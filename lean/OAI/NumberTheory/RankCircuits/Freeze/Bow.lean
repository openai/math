module
public import OAI.NumberTheory.RankCircuits.EC.Job

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

theorem grid_full (x : Grid J.d) : x.val ∈ J.full :=
  J.main_full (E.level_mono J.d_dvd (E.grid_level _ x.prop))

def strain (σ : J.Gal) : AddAut (Grid J.d) where
  toEquiv := (E.auto (J.act σ)).toEquiv.subtypeEquiv (fun _ => (E.auto_grid _).symm)
  map_add' x y := Subtype.ext (map_add (E.auto (J.act σ)) x.val y.val)

theorem coe_strain (σ : J.Gal) (x : Grid J.d) :
    (J.strain σ x).val = E.auto (J.act σ) x := rfl

@[simp] theorem strain_one : J.strain 1 = 0 := by
  ext x
  exact J.auto_act_one (J.grid_full x)

theorem strain_mul (σ τ : J.Gal) : J.strain (σ*τ) = J.strain σ + J.strain τ := by
  ext x
  exact J.auto_act_mul σ τ (J.grid_full x)

@[simp] theorem strain_inv (σ : J.Gal) : J.strain σ⁻¹ = -J.strain σ :=
  eq_neg_of_add_eq_zero_left (by rw [← strain_mul]; simp)

def bow : Bichar (Grid J.d) J.K where
  toFun x y := ⟨_, J.chi_mem (J.d_dvd.trans J.main_dvd) x y⟩
  nz x y h := (Grid.chi J.d).nz x y (congrArg J.incl h)
  left x y z := J.incl.injective ((Grid.chi J.d).left x y z)
  right x y z := J.incl.injective ((Grid.chi J.d).right x y z)

theorem incl_bow (x y : Grid J.d) : J.incl (J.bow x y) = Grid.chi J.d x y := rfl

theorem bow_perfect : J.bow.Perfect where
  self x := J.incl.injective ((Grid.perfect _).self x)
  detect x h := (Grid.perfect _).detect x (fun y => congrArg J.incl (h y))

/-- A basis of the grid. -/
def strut : Fin 2 → Grid J.d :=
  ![Grid.ofPair (1,0), Grid.ofPair (0,1)]

theorem strut_span (x : Grid J.d) :
    ∃ i j : ℤ, x = i • J.strut 0 + j • J.strut 1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Grid.ofPair.surjective x
  refine ⟨a.val,b.val,?_⟩
  change _ = _ • Grid.ofPair (1,0) + _ • Grid.ofPair (0,1)
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  congr 1; ext <;> simp

theorem exists_on_strut (v : Fin 2 → Grid J.d) :
    ∃ f : Grid J.d →+ Grid J.d, ∀ i, f (J.strut i) = v i := by
  let g := Grid.ofPair (n := J.d)
  let f : ZMod J.d × ZMod J.d →+ ZMod J.d × ZMod J.d :=
    { toFun := fun x => x.1 • g.symm (v 0) + x.2 • g.symm (v 1)
      map_zero' := by simp
      map_add' := by intros; simp [add_smul]; abel }
  refine ⟨g.toAddMonoidHom.comp (f.comp g.symm.toAddMonoidHom), ?_⟩
  intro i; fin_cases i <;> simp [f, g, strut]

def doStrut : (Grid J.d →+ Grid J.d) ≃+ (Fin 2 → Grid J.d) where
  toFun f i := f (J.strut i)
  invFun v := (J.exists_on_strut v).choose
  right_inv v := funext ((J.exists_on_strut v).choose_spec)
  left_inv f := by
    apply AddMonoidHom.ext; intro x
    obtain ⟨i,j,rfl⟩ := J.strut_span x
    simp only [map_add,map_zsmul,(J.exists_on_strut _).choose_spec]
  map_add' _ _ := rfl

theorem doStrut_apply (f : Grid J.d →+ Grid J.d) (i : Fin 2) :
    J.doStrut f i = f (J.strut i) := rfl

theorem on_strut (v : Fin 2 → Grid J.d) (i : Fin 2) :
    J.doStrut.symm v (J.strut i) = v i :=
  congrFun (J.doStrut.apply_symm_apply v) i

open Classical in
/-- Galois drift at master level. -/
def drift (σ : J.Gal) (P : Pt) : Grid J.d :=
  if h : P ∈ E.level J.d then ⟨_, E.drift_grid (J.act σ) h⟩ else 0

theorem drift_val (σ : J.Gal) {P : Pt} (h : P ∈ E.level J.d) :
    (J.drift σ P).val = E.auto (J.act σ) P - P := by
  rw [drift,dite_eq_left h]

theorem drift_mul (σ τ : J.Gal) {P : Pt} (h : P ∈ E.level J.d) :
    J.drift (σ*τ) P = J.strain σ (J.drift τ P) + J.drift σ P := by
  apply Subtype.ext
  rw [drift_val _ _ h, J.auto_act_mul _ _ (J.main_full (E.level_mono J.d_dvd h))]
  rw [AddSubgroup.coe_add,coe_strain,drift_val _ _ h,drift_val _ _ h,map_sub]
  abel

end OAI.NumberTheory.RankCircuits.EC.Job
