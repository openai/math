module
public import OAI.NumberTheory.ShaFiniteness.Arch.Frame
public import OAI.NumberTheory.ShaFiniteness.Jets.Forward

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC NSA Pas Jets

variable {E : Geo} {u : Param} {M : Type}

section
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : Arena E u K}
  (S : Switch A M)

def Switch.fixture (i : u.Index) : Fixture A (u.lvl i) :=
  ⟨u.lvl_dvd i,S.b,S.b_mem,S.b_tors,S.avoid⟩

lemma Switch.site_z (i σ) : (S.fixture i).Site (S.z i σ) :=
  ⟨S.z_mem i σ,S.avoid_z i σ⟩

lemma Switch.site_t (i t) : (S.fixture i).Site (A.iso t) :=
  (S.fixture i).site_grid (A.iso t).property

def Switch.gates (l : Layout u M) (i : u.Index) :=
  Jets.gates A l (u.lvl_dvd i) (S.β i)

end

namespace Jets

def wheel (u : Param) : List u.Index :=
  none :: ((List.finRange u.cap).map some)

namespace Workshop

variable {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena)
    (l : Layout u M) (S : Switch D.arena M)

section
variable (i : u.Index) (P : Pt) (a : Option (Arc E D.K))

def bend : D.script.R := Op.inflate (W.station i) (twist _ _ (S.gates l i))

def raw : D.script.R := Op.inflate (W.both i)
  (Op.ofMatrix ★[j := u.j D.n s i,k := u.k D.n s]((S.fixture i).forward P a j k))

def term : D.script.R :=
  Ring.inverse (W.bend l S i) * W.raw S i P a * W.bend l S i

end

def ride (σ : D.script.Br) (P : u.Index → Pt) (a : u.Index → Option (Arc E D.K)) :
    D.script.R :=
  ((wheel u).map (fun i => W.term l S i (P i) (a i))).prod *
    Op.gate ((perm D l σ)⁻¹)

def hub : D.script.Bop :=
  fun σ => W.ride l S σ (fun i => S.z i σ) (fun _ => none)

structure Routes : Prop where
  eligible (σ) : Eligible D.n l.safe (W.hub l S σ)
  onPool (σ) : OnPort W.pool (W.hub l S σ)
  clears (σ) : Clears D.n (s * u.X ^ 39) (W.hub l S σ)
  idle : S.z = 0 → ∀ σ, W.hub l S σ = Op.gate ((perm D l σ)⁻¹)
  close (σ P a) : (∀ i, (S.fixture i).Site (P i)) →
    Close W J l S (W.ride l S σ P (fun _ => none)) (W.ride l S σ P a)
  endpoint (σ t) : Endpoint W J l S σ t
    (W.ride l S σ (fun i => D.arena.iso (t i)) (fun _ => none))

end Workshop

section
variable {A : Obj.{0}} [HIdx A] {K G : Type} [Field K] [Group G]

lemma via {X Y : Op A K G} {i j g} (h : (X * Y).coeff i j g ≠ 0) :
    ∃ k g₁ g₂, X.coeff i k g₁ ≠ 0 ∧ Y.coeff k j g₂ ≠ 0 := by
  standardize with h
  have ne : (X * Y) i j ≠ 0 := fun e => h (by simp [e])
  rw [Matrix.mul_apply] at ne
  obtain ⟨k,_,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have aux {x : MonoidAlgebra K G} (hx : x ≠ 0) : ∃ a, x.coeff a ≠ 0 := by
    by_contra! h0
    exact hx (by ext; simp [h0])
  obtain ⟨a,ha⟩ := aux (left_ne_zero_of_mul hne)
  obtain ⟨b,hb⟩ := aux (right_ne_zero_of_mul hne)
  exact ⟨k,a,b,ha,hb⟩

end

variable {D : ActData E u} {s : ℝ} {W : Workshop D s}

lemma Tri.mul {X Y} (hx : Tri W X) (hy : Tri W Y) : Tri W (X * Y) := by
  intro x y g h
  obtain ⟨_,_,_,h₁,h₂⟩ := via h
  exact (hx _ _ _ h₁).trans (hy _ _ _ h₂)

lemma Tri.gate (g : Gate) : Tri W (Op.gate g) := by
  intro x y a h
  rw [Op.coeff_gate] at h
  split at h
  next he => rw [he.1]
  exact (h rfl).elim

lemma plug_ne {A S : Obj.{0}} [HIdx A] {K : Type} [Field K] {p : HP S A}
    {B : HMatrix A A K} {x y g}
    (h : (Op.inflate p (Op.ofMatrix B) : Op S K Gate).coeff x y g ≠ 0) :
    B (p x) (p y) ≠ 0 := by
  have hh := Op.coeff_ne_of_inflate h
  rw [Op.coeff_ofMatrix] at hh
  split at hh
  · exact hh
  · exact (hh rfl).elim

namespace Workshop

variable (W) (l : Layout u M) (S : Switch D.arena M) (i : u.Index) {P : Pt}
  (a : Option (Arc E D.K))

lemma both_apply (x : D.S) : W.both i x = ipair (W.station i x) (W.probe x) :=
  hpPair_apply ..

lemma raw_unit (hp : (S.fixture i).Site P) : IsUnit (W.raw S i P a) := by
  apply Op.inflate_isUnit
  rw [Op.isUnit_ofMatrix,isUnit_iff_exists]
  have hj := (u.j_sized D.large W.pos i).dyadic
  standardize with hj
  rw [← isUnit_iff_exists]
  exact hp.forward_unit a hj _

lemma raw_tri (hp : (S.fixture i).Site P) : Tri W (W.raw S i P a) := by
  intro x y g h
  unfold raw at h
  have he := plug_ne h
  rw [both_apply,both_apply] at he
  have hj := (u.j_sized D.large W.pos i).dyadic
  standardize with hj he
  by_contra hn
  refine he (Subtype.ext ?_)
  rw [hp.forward_copy a hj _ _ _,Jet.flat_coeff]
  exact ite_eq_right (fun h => hn h)

def hubFrame (W : Workshop D s) (i : u.Index) : Arch.Frame D (u.lvl i) where
  point := Arch.Frame.readPoint (W.station i)
  raw := 1

lemma bend_eq : W.bend l S i = (W.hubFrame i).bend (S.gates l i) :=
  (W.hubFrame i).inflate_twist _ _ rfl

lemma bend_unit : IsUnit (W.bend l S i) := by
  rw [bend_eq]
  exact Arch.Frame.bend_unit ..

lemma bend_good : (W.bend l S i).Good D.n := by
  rw [bend_eq]
  exact Arch.Frame.bend_good ..

lemma bend_inv_good : (Ring.inverse (W.bend l S i)).Good D.n := by
  rw [bend_eq,Arch.Frame.bend_inverse]
  exact Arch.Frame.bend_good ..

lemma bend_inv : Ring.inverse (W.bend l S i) =
    Op.inflate (W.station i) (twist _ _ (S.gates l i)⁻¹) := by
  rw [bend_eq,Arch.Frame.bend_inverse,(W.hubFrame i).inflate_twist _ _ rfl]

lemma bend_inv_unit : IsUnit (Ring.inverse (W.bend l S i)) := by
  rw [bend_eq,Arch.Frame.bend_inverse]
  exact Arch.Frame.bend_unit ..

lemma station_tri (X : Op _ D.K Gate) : Tri W (Op.inflate (W.station i) X) :=
  fun _ _ _ h => by rw [Op.diag_inflate (W.orth_probe i).symm h]

lemma bend_tri : Tri W (W.bend l S i) :=
  W.station_tri _ _

lemma bend_inv_tri : Tri W (Ring.inverse (W.bend l S i)) := by
  rw [bend_inv]
  exact W.station_tri _ _

lemma term_unit (hp : (S.fixture i).Site P) : IsUnit (W.term l S i P a) :=
  ((W.bend_inv_unit ..).mul (W.raw_unit _ _ _ hp)).mul (W.bend_unit ..)

lemma term_tri (hp : (S.fixture i).Site P) : Tri W (W.term l S i P a) :=
  ((W.bend_inv_tri l S i).mul (W.raw_tri _ _ _ hp)).mul (W.bend_tri l S i)

end Workshop
end Jets
end OAI.NumberTheory.ShaFiniteness
