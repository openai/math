module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.MixedLoci

/-!
# Real analytic Hodge beams
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
open Filter Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

variable {z : ℂ}

omit [DecidableEq n] in
lemma star_analytic {f : ℂ → n → ℂ} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t ↦ star (f t)) z :=
  .pi fun i ↦ (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (h.pi_apply i)

/-- Every vector extends to a local real analytic section. -/
def Beams (z : ℂ) (G : ℂ → Sub n) : Prop :=
  ∀ x ∈ G z, ∃ f : ℂ → n → ℂ, f z = x ∧ AnalyticAt ℝ f z ∧ ∀ᶠ t in 𝓝 z, f t ∈ G t

namespace Beams
variable {G H : ℂ → Sub n}

section
omit [DecidableEq n]

lemma const (V : Sub n) : Beams z (fun _ ↦ V) :=
  fun x hx ↦ ⟨fun _ ↦ x,rfl,analyticAt_const,Eventually.of_forall fun _ ↦ hx⟩

lemma congr (g : Beams z G) (e : G =ᶠ[𝓝 z] H) : Beams z H := by
  intro x hx
  obtain ⟨f,ef,a,p⟩ := g x (e.self_of_nhds.symm ▸ hx)
  exact ⟨f,ef,a,e.mp (p.mono fun _ ht eq ↦ eq ▸ ht)⟩

lemma conj (g : Beams z G) : Beams z (fun t ↦ conjSub (G t)) := by
  intro x hx
  obtain ⟨f,ef,a,p⟩ := g _ ((mem_conjSub ..).mp hx)
  exact ⟨_, by rw [ef,star_star], star_analytic a,
    p.mono fun _ ht ↦ (mem_conjSub ..).mpr (by rwa [star_star])⟩

lemma sup (g : Beams z G) (h : Beams z H) : Beams z (fun t ↦ G t ⊔ H t) := by
  intro x hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨f,rfl,a,p⟩ := g x hx
  obtain ⟨k,rfl,b,q⟩ := h y hy
  exact ⟨_,rfl,a.fun_add b,(p.and q).mono fun _ ht ↦ Submodule.add_mem_sup ht.1 ht.2⟩

lemma iSup {ι : Sort*} {G : ι → ℂ → Sub n} (g : ∀ i, Beams z (G i)) :
    Beams z (fun t ↦ ⨆ i, G i t) := by
  intro x hx
  refine Submodule.iSup_induction (motive := fun x ↦ ∃ f : ℂ → n → ℂ, f z = x ∧
    AnalyticAt ℝ f z ∧ ∀ᶠ t in 𝓝 z, f t ∈ ⨆ i, G i t) _ hx ?_ ?_ ?_
  · intro i x hx
    obtain ⟨f,rfl,a,p⟩ := g i x hx
    exact ⟨_,rfl,a,p.mono fun _ ht ↦ Submodule.mem_iSup_of_mem i ht⟩
  · exact ⟨fun _ ↦ 0,rfl,analyticAt_const,Eventually.of_forall fun _ ↦ Submodule.zero_mem _⟩
  · intro x y hx hy
    obtain ⟨f,rfl,a,p⟩ := hx
    obtain ⟨k,rfl,b,q⟩ := hy
    exact ⟨_,rfl,a.fun_add b,(p.and q).mono fun _ ht ↦ Submodule.add_mem _ ht.1 ht.2⟩

end

lemma assemble (g : Beams z G) (h : Beams z H) (s : G z ⊔ H z = ⊤) :
    ∃ X Y : ℂ → Matrix n n ℂ, AnalyticAt ℝ X z ∧ AnalyticAt ℝ Y z ∧
      X z + Y z = 1 ∧ ∀ᶠ t in 𝓝 z, ∀ v, X t *ᵥ v ∈ G t ∧ Y t *ᵥ v ∈ H t := by
  have col (j) : ∃ x y : ℂ → n → ℂ,
      AnalyticAt ℝ x z ∧ AnalyticAt ℝ y z ∧
      x z + y z = (1 : Matrix n n ℂ).col j ∧ ∀ᶠ t in 𝓝 z, x t ∈ G t ∧ y t ∈ H t := by
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp (show (1 : Matrix n n ℂ).col j ∈ G z ⊔ H z by
      rw [s]; trivial)
    obtain ⟨x,rfl,a,p⟩ := g _ hv
    obtain ⟨y,rfl,b,q⟩ := h _ hw
    exact ⟨_,_,a,b,e,p.and q⟩
  choose x y a b e p using col
  refine ⟨fun t ↦ of fun i j ↦ x j t i,fun t ↦ of fun i j ↦ y j t i,
    analyticAt_matrix_iff.mpr (fun i j ↦ (a j).pi_apply i),
    analyticAt_matrix_iff.mpr (fun i j ↦ (b j).pi_apply i),
    Matrix.ext (fun i j ↦ congrFun (e j) i),?_⟩
  have mem (X : Matrix n n ℂ) (V : Sub n) (hs : ∀ j, X.col j ∈ V) (v) : X *ᵥ v ∈ V := by
    have le : X.mulVecLin.range ≤ V := by
      rw [range_mulVecLin,Submodule.span_le]; rintro _ ⟨j,rfl⟩; exact hs j
    exact le ⟨_,rfl⟩
  exact (eventually_all.mpr p).mono fun t ht v ↦
    ⟨mem _ _ (fun j ↦ (ht j).1) v,mem _ _ (fun j ↦ (ht j).2) v⟩

lemma chart {M : ℂ → Matrix n n ℂ} (h : AnalyticAt ℝ M z) (e : M z = 1) :
    AnalyticAt ℝ (fun t ↦ (M t)⁻¹) z ∧ ∀ᶠ t in 𝓝 z, M t * (M t)⁻¹ = 1 :=
  ⟨h.matrix_inv (e.symm ▸ isUnit_one),
    (h.matrix_det.continuousAt.eventually_ne (by rw [e,det_one]; exact one_ne_zero)).mono
      (fun _ ht ↦ mul_nonsing_inv _ ht.isUnit)⟩

lemma transverse (g : Beams z G) (h : Beams z H) (s : G z ⊔ H z = ⊤) :
    Beams z (fun t ↦ G t ⊓ H t) := by
  obtain ⟨X,Y,a,b,e,p⟩ := g.assemble h s
  obtain ⟨c,q⟩ := chart (a.fun_add b) e
  intro x hx
  obtain ⟨u,rfl,i,hu⟩ := g x hx.1
  obtain ⟨v,ev,j,hv⟩ := h _ hx.2
  refine ⟨fun t ↦ u t - (X t *ᵥ ((X t + Y t)⁻¹ *ᵥ (u t - v t))), by simp [ev],
    i.fun_sub (a.matrix_mulVec (c.matrix_mulVec (i.fun_sub j))), ?_⟩
  filter_upwards [p,q,hu,hv] with t pt qt ut vt
  let w := (X t + Y t)⁻¹ *ᵥ (u t - v t)
  have r : X t *ᵥ w + Y t *ᵥ w = u t - v t := by
    rw [← add_mulVec, show w = _ from rfl, mulVec_mulVec, qt, one_mulVec]
  have e : u t - X t *ᵥ w = Y t *ᵥ w + v t := by
    rw [sub_eq_iff_eq_add, add_comm, ← add_assoc, r, sub_add_cancel]
  exact ⟨(G t).sub_mem ut (pt w).1,e.symm ▸ (H t).add_mem (pt w).2 vt⟩

lemma transverse_in (g : Beams z G) (h : Beams z H)
    (V : Sub n) (eq : ∀ᶠ t in 𝓝 z, G t ⊔ H t = V) :
    Beams z (fun t ↦ G t ⊓ H t) := by
  obtain ⟨W,c⟩ := V.exists_isCompl
  refine (g.transverse (h.sup (const W)) (by rw [← sup_assoc, eq.self_of_nhds, c.sup_eq_top])).congr ?_
  refine eq.mono (fun t e ↦ ?_)
  have le : G t ≤ V := e ▸ le_sup_left
  have he : H t ≤ V := e ▸ le_sup_right
  calc
    G t ⊓ (H t ⊔ W) = (G t ⊓ V) ⊓ (H t ⊔ W) := by rw [inf_of_le_left le]
    _ = G t ⊓ H t := by rw [inf_assoc, sup_comm, ← inf_sup_assoc_of_le W he, c.inf_eq_bot, bot_sup_eq]

lemma action {ι : Type} {L : ι → ℂ → Sub n} (g : ∀ i, Beams z (L i))
    (top : ⨆ i, L i z = ⊤) (T : ℂ → Matrix n n ℂ)
    (eig : ∀ i, ∃ c : ℂ, ∀ᶠ t in 𝓝 z, ∀ x ∈ L i t, T t *ᵥ x = c • x) :
    AnalyticAt ℝ T z := by
  have all (v) : ∃ x : ℂ → n → ℂ, x z = v ∧
      AnalyticAt ℝ x z ∧ AnalyticAt ℝ (fun t ↦ T t *ᵥ x t) z := by
    refine Submodule.iSup_induction (motive := fun v ↦ ∃ x : ℂ → n → ℂ, x z = v ∧
      AnalyticAt ℝ x z ∧ AnalyticAt ℝ (fun t ↦ T t *ᵥ x t) z) (fun i ↦ L i z)
      (x := v) (by rw [top]; trivial) ?_ ?_ ?_
    · intro i v hv
      obtain ⟨x,rfl,a,p⟩ := g i v hv
      obtain ⟨c,h⟩ := eig i
      refine ⟨_,rfl,a,(analyticAt_const (v := c) |>.fun_smul a).congr ?_⟩
      exact (p.and h).mono fun _ ht ↦ (ht.2 _ ht.1).symm
    · exact ⟨fun _ ↦ 0,rfl,analyticAt_const,by simp only [mulVec_zero]; exact analyticAt_const⟩
    · rintro _ _ ⟨x,rfl,a,p⟩ ⟨y,rfl,b,q⟩
      exact ⟨_,rfl,a.fun_add b,by simp only [mulVec_add]; exact p.fun_add q⟩
  choose x e a b using fun j ↦ all ((1 : Matrix n n ℂ).col j)
  let M (t) := of fun i j ↦ x j t i
  have am : AnalyticAt ℝ M z := analyticAt_matrix_iff.mpr fun i j ↦ (a j).pi_apply i
  have tm : AnalyticAt ℝ (fun t ↦ T t * M t) z :=
    analyticAt_matrix_iff.mpr fun i j ↦ (b j).pi_apply i
  obtain ⟨c,q⟩ := chart am (Matrix.ext fun i j ↦ congrFun (e j) i)
  exact (tm.matrix_mul c).congr (q.mono fun _ h ↦ by simp only [Matrix.mul_assoc,h,Matrix.mul_one])

end Beams

lemma piece_del (h : A.IsMHS id) :
    A.hodgePiece id = delignePiece (A.W id) (A.F id) (fun q ↦ conjSub (A.F id q)) := by
  obtain ⟨M,hM⟩ := h
  rw [hM.hodgePiece_eq, hM.W_eq, hM.F_eq]
  rfl

lemma analytic_inv_GL {p : ℂ → GL n ℂ}
    (h : AnalyticAt ℝ (fun t ↦ (p t).val) z) :
    AnalyticAt ℝ (fun t ↦ (p t)⁻¹.val) z := by
  simpa using h.matrix_inv (p z).isUnit

namespace Sun

variable [ArchTateTheory] [HodgePolar] [Marked.GenericSources] [Spread.BasicFacts.{0}]
variable {U : Set ℂ} {σ : qbar →+* ℂ} (s : Sun e a σ U)

lemma action (h : Dawn op e a) (t : HT) :
    AnalyticOnNhd ℝ (fun x ↦ ((s.X x).T t).val) U := by
  intro z hz
  let W (x) := (s.X x).W id
  let Q (x) := (s.X x).F id
  let C (x p) := conjSub (Q x p)
  have m (x) (hx : x ∈ U) := (s.fiber x hx).mhs
  have g (w p : ℤ) : Beams z (fun x ↦ W x w ⊓ Q x p) := by
    obtain ⟨S,eq⟩ := h.glows w p
    have mem (x) (hx : x ∈ U) (v) :
        v ∈ W x w ⊓ Q x p ↔ (s.X x).P.val *ᵥ v ∈ S.val (s.ev x) := by
      rw [eq _ _ (s.fiber x hx),glow,Polarization.weight,filtration,
        ← InfHomClass.map_inf,gl_mem_glSub]
    intro v hv
    obtain ⟨y,ey⟩ := (mem _ hz _).mp hv
    refine ⟨_, ?_, (analytic_inv_GL (s.period hz).restrictScalars).matrix_mulVec
      ((s.mat hz S.inc).restrictScalars.matrix_mulVec (analyticAt_const (v := y))), ?_⟩
    · rw [mulVecLin_apply] at ey
      rw [ey,mulVec_mulVec,Units.inv_mul,one_mulVec]
    · filter_upwards [s.opn.mem_nhds hz] with x hx
      exact (mem x hx _).mpr ⟨y,by rw [mulVec_mulVec,Units.mul_inv,one_mulVec,mulVecLin_apply]⟩
  have b (w p : ℤ) : Beams z (fun x ↦ W x w ⊓ C x p) :=
    (g w p).conj.congr (by
      filter_upwards [s.opn.mem_nhds hz] with x hx
      simp only [C,W,InfHomClass.map_inf,conj_W (m x hx)])
  refine Beams.action (L := fun i x ↦ (s.X x).hodgePiece id i) ?_ (m z hz).exhausts _
    (fun i ↦ ⟨_,Eventually.of_forall fun _ _ hv ↦ mem_hodgePiece.mp hv t⟩)
  rintro ⟨p,q⟩
  have tail : Beams z (fun x ↦ deligneTail (W x) (C x) (p+q) p) :=
    Beams.iSup fun _ ↦ Beams.iSup fun _ ↦ b _ _
  refine ((g (p+q) p).transverse_in ((b (p+q) q).sup tail) (s.W (p+q)) ?_).congr ?_
  · filter_upwards [s.opn.mem_nhds hz] with x hx
    dsimp only [W,C,Q]
    rw [sup_comm (_ ⊓ conjSub _), ← sup_assoc, (m x hx).opposed.sup_tail,
      sup_eq_left.mpr inf_le_left, s.weight x hx]
  · filter_upwards [s.opn.mem_nhds hz] with x hx
    rw [piece_del (m x hx)]
    rfl

end Sun

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
