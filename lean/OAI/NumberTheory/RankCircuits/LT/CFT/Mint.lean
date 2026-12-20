module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Plate
public import OAI.NumberTheory.RankCircuits.LT.CFT.Upper
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Base

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {S : Parcel} (b : Breath L S)

private lemma mark [Gust] (fl : Flag t) :
    ∃ σ : Mark t b, Function.Surjective σ ∧
      ∀ᶠ x in comap Ade.diagU (head S), ∃ h, σ (press t b x h) = 0 := by
  obtain ⟨s,n,k,u⟩ := fl
  have kill (y) : (s.comp (B.diagU none)) (t.NU y) = 1 := by
    have : t.NBU none (B.diagU none y) = B.diagU none (t.NU y) :=
      Units.ext (B.normMap_diag ..)
    rw [MonoidHom.comp_apply, ← this,k]
  obtain ⟨σ,m⟩ := mark_extend t b _ kill
  obtain ⟨d,hd,f⟩ := b.open_ball
  have tip : ∀ᶠ x in head S, s (Ade.getU none x) = 1 ∧
      ∀ p ∈ S, dist (x.val (some p)) 1 ≤ d := by
    refine (head_none.eventually n).and ((eventually_all_finset S).mpr ?_)
    exact fun p hp => ((Units.continuous_val.tendsto _).comp (head_some hp))
      (Metric.closedBall_mem_nhds _ hd)
  have mem (a : Kˣ)
      (h : ∀ p ∈ S, dist ((Ade.diagU a).val (some p)) 1 ≤ d) :
      liftTok t a ∈ b.U := by
    apply f
    change Soft _ _ (t.i a.val - 1)
    simpa using (soft_iff.mpr h).map t.i
  have eq (a : Kˣ) : Ade.getU none (Ade.diagU a) = B.diagU none a :=
    Units.ext (Ade.diag_apply ..)
  refine ⟨σ,fun z => ?_, ?_⟩
  · obtain ⟨x,hx⟩ := u ((Multiplicative.ofAdd z)⁻¹)
    obtain ⟨a,ea,ha⟩ := adjust tip (Ade.postU none x)
    rw [map_mul,eq,show Ade.getU none (Ade.postU none x) = x from
      Units.ext (Ade.post_apply _),map_mul,hx,inv_mul_eq_one] at ea
    have ma := mem a (fun p hp => by
      specialize ha p hp
      rw [Units.val_mul,Ade.mul_apply,
        show (Ade.postU none x).val (some p) = 1 from Ade.post_apply_of_ne (by simp) _,
        one_mul] at ha
      exact ha)
    exact ⟨_, (m a ma).trans (congrArg Multiplicative.toAdd ea.symm)⟩
  · filter_upwards [tendsto_comap.eventually tip] with a h
    refine ⟨mem a h.2, ?_⟩
    rw [m,MonoidHom.comp_apply, ← eq,h.1]; rfl

abbrev Mint (σ : Mark t b) := Multiplicative (b.Mint (rotor t) σ)

structure Strike (σ : Mark t b) (θ : Ide K →* Mint t b σ) : Prop where
  near : ∀ᶠ x in comap Ade.diagU (head S), ∃ h, σ (press t b x h) = 0
  surj : Function.Surjective σ
  nh : ∀ᶠ x in 𝓝 1, θ x = 1
  prin : ∀ a, θ (Ade.diagU a) = 1
  norm : ∀ y, θ (t.NAU y) = 1
  onto : Function.Surjective θ

lemma strike [Gust] (c : ClearSky L S) (fl : Flag t) :
    ∃ σ θ, Strike t b σ θ := by
  obtain ⟨σ,s,n⟩ := mark t b fl
  let j := (rotor_cover t).signet b σ
  let f : Ide K →* Mint t b σ :=
    { toFun := fun x => Multiplicative.ofAdd (j (bill x))
      map_one' := by rw [bill_one,map_zero]; rfl
      map_mul' := fun _ _ => by rw [bill_mul,map_add]; rfl }
  have fx (x) : f x = Multiplicative.ofAdd (j (bill x)) := rfl
  obtain ⟨θ,pr,l,_⟩ := correct (A:=Mint t b σ) (S:=S) f (by
    filter_upwards [n] with x hx
    obtain ⟨h,k⟩ := hx
    rw [fx,bill_diag]
    exact congrArg Multiplicative.ofAdd
      ((rotor_cover t).signet_div b σ c (Additive.ofMul x) h k))
  refine ⟨σ,θ,n,s, ?_, pr, ?_, ?_⟩
  · filter_upwards [l.filter_mono nhds_head,bill_flat] with x h k
    rw [h,fx,k,map_zero]; rfl
  · intro y
    have lift : ∀ᶠ z in head S, θ (t.NAU z) = 1 := by
      filter_upwards [(head_norm t).eventually l] with z h
      rw [h,fx]
      refine congrArg Multiplicative.ofAdd
        (((rotor_cover t).signet_zero b σ _).mpr ⟨0,by simp,
          lay S (bill z),by rw [norm_tail t c]; simp⟩)
    obtain ⟨a,h⟩ := adjust lift y
    rwa [map_mul,NAU_diag,map_mul,pr,mul_one] at h
  · intro z
    obtain ⟨J,g,e⟩ := (rotor_cover t).signet_onto b σ z.toAdd
    obtain ⟨x,h,k⟩ := trunk_lift (c.below t.i) g
    refine ⟨x, ?_⟩
    rw [tip l h,fx,k]
    exact congrArg Multiplicative.ofAdd e
