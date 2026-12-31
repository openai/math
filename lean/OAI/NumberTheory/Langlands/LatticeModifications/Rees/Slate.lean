module
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Edges
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank comparison of integer path matrices through `Carries`

Along a PB step a vertex's length stays constant. Rank of a matrix of forms
can only decrease, by applying an image length inequality to a short-exact
diagram. Take limits to compare matrix ranks of `δ` and `ω` in `Carries`.
This comparison does not require any coherence (e.g. cube relations).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open scoped Ac

variable {C D : Ac.{0}}

lemma through_three [Abel C] (ℓ : Length C ℝ)
    {A B M A' B' M' : C}
    {i : Mor A M} {j : Mor A' M'} {p : Mor M B} {q : Mor M' B'}
    {a : Mor A A'} {b : Mor B B'} {f : Mor M M'}
    (jm : j.Monic) (pe : p.Epic) (z : j ≫ₐ q = 0)
    (l : a ≫ₐ j = i ≫ₐ f) (r : f ≫ₐ q = p ≫ₐ b) :
    ℓ.rk b + ℓ.rk a ≤ ℓ.rk f := by
  rw [← ℓ.rk_seq_add f q, r, ℓ.rk_epic_seq pe, ← ℓ.rk_seq_monic a jm]
  apply add_le_add le_rfl
  refine ℓ.sb_mono (le_inf ?_ ?_)
  · rw [l]
    exact Mor.range_seq_le _ _
  · rw [Mor.range_le_ker_iff, Mor.seq_assoc, z, Mor.seq_zero]

lemma same_rank [Abel C] (ℓ : Length C ℝ)
    {A B A' B' : C} (i : IsoA A A') (j : IsoA B B')
    {f : Mor A B} {g : Mor A' B'} (h : f ≫ₐ j.hom = i.hom ≫ₐ g) : ℓ.rk f = ℓ.rk g := by
  rw [← ℓ.rk_seq_monic f j.hom_isIso.monic, h, ℓ.rk_epic_seq i.hom_isIso.epic]

variable {I K : Type*} [Finite I] [Finite K]

private lemma columns [Abel C] {X Y L : I → C}
    {a : ∀ i, Mor (Y i) (X i)} {b : ∀ i, Mor (Y i) (L i)}
    {c : ∀ i, Mor (X i) (L i)} {d : ∀ i, Mor (L i) (L i)}
    (h : ∀ i, ShortExactA (bip.lift (a i) (b i)) (bip.desc (c i) (d i))) :
    (bip.lift (bipro.map a) (bipro.map b)).Monic ∧
      (bip.desc (bipro.map c) (bipro.map d)).Epic ∧
      bip.lift (bipro.map a) (bipro.map b) ≫ₐ bip.desc (bipro.map c) (bipro.map d) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Mor.monic_of_cancel (fun u v z => bipro.ext_in fun i => (h i).monic.cancel.mp ?_)
    have t := congrArg (· ≫ₐ bip.map (bipro.proj X i) (bipro.proj L i)) z
    refine bip.ext_in ?_ ?_
    · simpa using congrArg (· ≫ₐ bip.fst) t
    · simpa using congrArg (· ≫ₐ bip.snd) t
  · refine Mor.epic_of_cancel (fun u v z => bipro.ext_out fun i => (h i).epic.cancel.mp ?_)
    have t := congrArg (bip.map (bipro.incl X i) (bipro.incl L i) ≫ₐ ·) z
    refine bip.ext_out ?_ ?_
    · simpa using congrArg (bip.inl ≫ₐ ·) t
    · simpa using congrArg (bip.inr ≫ₐ ·) t
  · rw [bip.lift_desc,bipro.map_seq_map,bipro.map_seq_map,← bipro.map_add]
    convert bipro.map_zero Y L using 2
    funext i
    exact (bip.lift_desc ..).symm.trans (h i).exact.seq_eq_zero

variable {X : Type*} {E : X → X → Type*}
  {x : I → X} {y : K → X} (a : ∀ k i, Form E (x i) (y k))

namespace Track

def matrix (f : Track E C) (a : ∀ k i, Form E (x i) (y k)) :
    Mor (bipro (fun i => f.obj (x i))) (bipro (fun k => f.obj (y k))) :=
  bipro.matrix (fun k i => f.val (a k i))

variable {f g l : Track E C}

lemma Hom.matrix_comm (u : Hom f g) :
    f.matrix a ≫ₐ bipro.map (fun k => u.app (y k)) =
      bipro.map (fun i => u.app (x i)) ≫ₐ g.matrix a := by
  apply bipro.ext
  intro k i
  simp [matrix,u.comm]

lemma post_matrix (f : Track E C) (F : AF C D) :
    F.map (f.matrix a) ≫ₐ (F.biproIso (fun k => f.obj (y k))).hom =
      (F.biproIso (fun i => f.obj (x i))).hom ≫ₐ (f.post F).matrix a := by
  simp_rw [matrix, val_post]
  exact F.biproIso_matrix _

lemma rk_post_matrix [Abel D] (f : Track E C) (F : AF C D) (ℓ : Length D ℝ) :
    ℓ.rk ((f.post F).matrix a) = ℓ.rk (F.map (f.matrix a)) :=
  (same_rank ℓ _ _ (post_matrix a f F)).symm

variable [Abel C]

lemma Iso.rk_matrix (i : Iso f g) (ℓ : Length C ℝ) :
    ℓ.rk (f.matrix a) = ℓ.rk (g.matrix a) :=
  same_rank ℓ (bipro.iso (fun j => i.app (x j))) (bipro.iso (fun k => i.app (y k)))
    (i.hom.matrix_comm a)

lemma Bounce.rk_matrix (b : Bounce f g l) (ℓ : Length C ℝ) :
    ℓ.rk (g.matrix a) ≤ ℓ.rk (f.matrix a) := by
  obtain ⟨m,n,p,q,h⟩ := b
  have h₁ := columns (fun i => h (x i))
  have h₂ := columns (fun k => h (y k))
  suffices ℓ.rk (l.matrix a) + ℓ.rk (g.matrix a) ≤ ℓ.rk (bip.map (f.matrix a) (l.matrix a)) by
    rwa [ℓ.rk_map, add_comm, add_le_add_iff_right] at this
  refine through_three ℓ h₂.1 h₁.2.1 h₂.2.2
    (i := bip.lift (bipro.map (fun i => m.app (x i))) (bipro.map (fun i => n.app (x i)))) ?_ ?_
  · apply bip.ext_in
    · simpa using m.matrix_comm a
    · simpa using n.matrix_comm a
  · apply bip.ext_out
    · simpa using p.matrix_comm a
    · simpa using q.matrix_comm a

lemma Bounce.len (b : Bounce f g l) (ℓ : Length C ℝ) (z : X) :
    ℓ (g.obj z) = ℓ (f.obj z) := by
  obtain ⟨m,n,p,q,h⟩ := b
  have := (ℓ.add (h z)).symm
  rwa [ℓ.bip, add_left_inj] at this

variable [Measured C] [Serre.Available.{0}]
  {T : Type} (U : UFrame T)
open Filter Topology

private lemma thru_len (W : (stagePlan U C).Seq) :
    Tendsto (fun t => len C ((stagePlan U C).eval t W)) U.f
      (𝓝 (len _ ((stagePlan U C).q W))) := by
  simpa [stagePlan,ENNReal.toReal_ofReal (Length.nonneg _ _)]
    using (stagePlan U C).tendsto_real ((stagePlan U C).q W)

lemma len_limit (b : T → Track E C) (h : Fits U b) (z : X) :
    Tendsto (fun t => len C ((b t).obj z)) U.f (𝓝 (len _ ((limit U b h).obj z))) :=
  thru_len U ((seq U b h).obj z)

lemma rk_limit (b : T → Track E C) (h : Fits U b) :
    Tendsto (fun t => (len C).rk ((b t).matrix a)) U.f (𝓝 ((len _).rk ((limit U b h).matrix a))) := by
  rw [limit, rk_post_matrix, ← Length.precomp_rk _ (stagePlan U C).q_exact]
  refine (thru_len U ((seq U b h).matrix a).range.obj).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← seq_eval h t, rk_post_matrix, ← Length.precomp_rk _ ((stagePlan U C).eval_exact t)]
  rfl

lemma len_diag (f : Track E C) (z : X) : len _ ((f.diag U).obj z) = len C (f.obj z) := by
  unfold diag
  exact tendsto_nhds_unique (len_limit U _ _ z) tendsto_const_nhds

lemma rk_diag (f : Track E C) :
    (len _).rk ((f.diag U).matrix a) = (len C).rk (f.matrix a) := by
  unfold diag
  exact tendsto_nhds_unique (rk_limit a U _ _) tendsto_const_nhds

end Track

variable [Abel C] [Measured C] {J : Type*} {δ : J → Track E C}

lemma PBPath.len_eq {f g : Track E C} (h : PBPath δ f g) (z : X) :
    len C (g.obj z) = len C (f.obj z) := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    refine Eq.trans ?_ ih
    rcases e with ⟨⟨i⟩⟩ | ⟨j,b⟩
    · exact ((len C).iso (i.app z)).symm
    · exact b.len _ _

lemma PBPath.matrix_rk {f g : Track E C} (h : PBPath δ f g) :
    (len C).rk (g.matrix a) ≤ (len C).rk (f.matrix a) := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    refine le_trans ?_ ih
    rcases e with ⟨⟨i⟩⟩ | ⟨j,b⟩
    · exact (i.rk_matrix a _).ge
    · exact b.rk_matrix a _

variable [Serre.Available.{0}] {P T : Type} {V : UFrame P} {U : UFrame T}
  {ω : J → Track E (stage U (stage V C))}


open Filter Topology

lemma Carries.len_eq (p : Carries V U δ ω) (j) (z : X) :
    len _ ((ω j).obj z) = len C ((δ j).obj z) := by
  obtain ⟨b,h,g,⟨i⟩⟩ := p j
  rw [← (len _).iso (i.app z), ← (δ j).len_diag V z]
  apply tendsto_nhds_unique (Track.len_limit U b h z)
  simp_rw [(g _).len_eq]
  exact tendsto_const_nhds

lemma Carries.matrix_rk (p : Carries V U δ ω) (j) :
    (len _).rk ((ω j).matrix a) ≤ (len C).rk ((δ j).matrix a) := by
  obtain ⟨b,h,g,⟨i⟩⟩ := p j
  rw [← i.rk_matrix, ← (δ j).rk_diag a V]
  exact le_of_tendsto' (Track.rk_limit a U b h) (fun t => (g t).matrix_rk a)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
