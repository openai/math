module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Stoke.Job.Stoke
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weft

/-!
# Unary kit: outer timing and proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open LinearAlgebra.Langlands

open AG Filter Topology

private lemma fuel {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V} {x y : V}
    (h : x ∈ C) {η : ℝ} (he : 0 < η) (he' : x - η • y ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ η) :
    x - t • y ∈ C := by
  apply (C.smul_mem_iff he).mp
  have p := C.add_mem (C.smul_mem (sub_nonneg.mpr hle) h) (C.smul_mem ht he')
  rwa [smul_sub,← add_sub_assoc, ← add_smul,sub_add_cancel,smul_comm t η, ← smul_sub] at p

variable {R : Roster} {S : Shape R} {A : Ordnance S} {p : Album A} {X : A.Rig}

private lemma windows (r : Riff X) (p : Album A) (hd : 0 < r.damage)
    {x : ℝ} (hx : 0 < x) :
    ∃ δ, 0 < δ ∧ ∀ U : r.Labels, (∀ i, p.μ ((U i)ᶜ) ≤ δ) → r.waste p U ≤ x := by
  obtain ⟨δ,hδ,_,he⟩ := Till.exists_cash_scale
    (P := fun δ => r.damage * (r.length * δ) ≤ x) (Weft.eventually_le (by simpa))
  refine ⟨δ,hδ,fun U ok => le_trans (mul_le_mul_of_nonneg_left ?_ hd.le) he⟩
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => ok i)

variable {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
  {w : Bean X.Fingers Unit I} {M H : X.Chord} {r : Riff X}

omit [Fintype I] [LinearOrder I] [Nonempty I] in
private lemma duration (h : r.Works p w (fun _ => M) H) {broad : ℝ} (hb : 0 < broad) :
    ∃ τ, 0 < τ ∧ Till.Cash τ ∧
      r.boost * (r.slope * τ) ≤ broad ∧
      r.J - (r.slope * τ) • M ∈ X.farm.special.gd.weak := by
  obtain ⟨η,hη,he⟩ := PointedCone.mem_algInterior_iff.mp h.positive (-M)
  rw [smul_neg, ← sub_eq_add_neg] at he
  obtain ⟨τ,hτ,cτ,boost,hle⟩ := Till.exists_cash_scale
    (P := fun τ => r.boost * (r.slope * τ) ≤ broad ∧ r.slope * τ ≤ η)
    (eventually_and.mpr ⟨Weft.eventually_le (by simpa), Weft.eventually_le (by simpa)⟩)
  exact ⟨τ,hτ,cτ,boost,fuel (GD.positive_weak h.positive) hη he (mul_pos h.slope hτ).le hle⟩

private lemma choose_kit
    (hp : PaidCrop p) (hv : A.Klavier) (hw : w.Law) (size : w.F.r = S.dim)
    (h : r.Works p w (fun _ => M) H)
    {L : X.Chord} {d : X.Notes} (ht : Thermal L d M H)
    {P} (hP : w.K^2 < P) (spread) {ε : ℝ} (hε : 0 < ε) :
    Kit r p w L d P spread ((p.crop X).gross M - ε) := by
  obtain ⟨broad,hb,fine⟩ := Baste.choose_snug hw hP spread
  obtain ⟨τ,hτ,cτ,boost,cover⟩ := duration h hb
  obtain ⟨δ,hδ,loss⟩ := windows r p h.damage (mul_pos (pow_pos (mul_pos h.slope hτ) S.dim) hε)
  obtain ⟨η,hη,hg⟩ := ht.fuel
  refine ⟨τ,hτ,cτ,min (η*r.slope) (1/τ),δ,
    lt_min (mul_pos hη h.slope) (one_div_pos.mpr hτ),hδ,?_⟩
  intro U ok slim a ha high ca
  have hprice : a/r.slope ≤ η := (div_le_iff₀ h.slope).mpr (le_min_iff.mp high).1
  have cap : a*τ ≤ 1 := (le_div_iff₀ hτ).mp (le_min_iff.mp high).2
  obtain ⟨n,hn,heat⟩ := ht.spare
  obtain ⟨b,sound,thin,ev⟩ := fine _ (mul_pos ha hτ) cap (ca.mul cτ) n hn
  refine ⟨b,sound,?_⟩
  have short : ∀ᶠ u in 𝓝[>] 0, τ*u ≤ r.bound := Weft.eventually_le (by simpa using h.bound)
  filter_upwards [ev,short] with u ⟨trial,snug,deep⟩ before cu
  refine ⟨trial,?_⟩
  let j : Stoke.Job X I := ⟨p,r,U,w,L,d,M,H,ε,τ,a,u,b⟩
  change j.Output
  refine Stoke.Job.Ready.output
    ⟨hp,hv,h,ok,ht.nonneg,hτ,cτ,cover,loss U slim,ha,ca,
      fuel ht.hot hη hg (div_pos ha h.slope).le hprice,
      fun _ lo hi => fuel ht.hot hn heat lo (hi.trans thin),
      trial.money,cu,before,sound.dim.trans size,snug,?_⟩
  intro x hit
  obtain ⟨i,dim,high⟩ := deep x hit
  exact ⟨i,dim,(mul_le_mul_of_nonneg_right boost trial.money.le).trans high⟩

theorem kitLaw (S : Shape R) : KitLaw S :=
  fun hp hv _ _ _ _ _ _ hw size _ _ _ h _ _ ht _ hP spread _ hε =>
    choose_kit hp hv hw size h ht hP spread hε

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
