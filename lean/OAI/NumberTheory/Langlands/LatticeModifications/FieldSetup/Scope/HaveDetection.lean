module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Discord
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Unwrap
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Rebase
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Flaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Remount

/-!
# Detection

Given two sites on which the fine period test fails to detect,
we put their labels in register by a small window. Uniform
polynomial cusp losses are important; thus we re-lift to
representatives of controlled height before recovery of
the rational re-framing.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Digit

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {q : l.Quake} {s : Bool}
  {x y : q.Site s}

private lemma register [HaveRep] [HaveBridge] {X Y : l.Plate q.shape s}
    (hx : toAuto X.h = x.label) (hy : toAuto Y.h = y.label)
    (xd : X.degree = x.plate.degree) (yd : Y.degree = y.plate.degree)
    {d g} {w : l.Window} (hw : l.shim w = (X.discord Y d g)⁻¹) :
    (x.window w).Common y := by
  constructor
  · rw [← X.toAuto_adjusted d] at hx
    rw [← Y.toAuto_adjusted d] at hy
    change l.view x.label w = y.label
    rw [← hx,← hy,l.view_toAuto_iff]
    refine ⟨g,1,?_⟩
    rw [hw,Plate.discord,map_one]
    group

  · rw [x.degree_window,← xd,← yd]
    have e := l.log_shim w
    rw [hw,map_inv,toAdd_inv,X.log_discord] at e
    have h : (X.degree : ℝ) - Y.degree = l.jump w.2.1 := by
      apply mul_left_cancel₀ (logP_pos p).ne'
      linarith
    have h' : X.degree - Y.degree = l.jump w.2.1 := by exact_mod_cast h
    omega

private lemma pass_test [HaveRep] {X Y : l.Plate q.shape s}
    (hx : toAuto X.h = x.label) (hy : toAuto Y.h = y.label)
    (xd : X.degree = x.plate.degree) (yd : Y.degree = y.plate.degree)
    {d m R σ} (test : x.Hidden y d m R σ) :
    (X.retTrack d m).PositiveTest (Y.retTrack d (-m)) (R/16) (100*σ) := by
  intro u hu hb
  have mx : toAuto X.h = toAuto x.plate.h := hx.trans x.toAuto_base.symm
  have my : toAuto Y.h = toAuto y.plate.h := hy.trans y.toAuto_base.symm
  rw [Plate.retTrack,Plate.rebase_period mx xd] at hu
  rw [Plate.retTrack,Plate.rebase_period my yd]
  obtain ⟨v,hv,e⟩ := test u hu (by linarith)
  exact ⟨v,hv,e.le⟩

variable (l)
variable [HaveLocale] [HaveBridge] [HaveRep] [HaveOkLie]

public theorem haveDetection : l.Detection where
  window x w d b j := x.window_fully w d b j
  thick h := l.thick_window h
  unique h _ k := l.unique_window h k
  mismatch h k := l.persisting h k
  hidden := by
    obtain ⟨δ,hδ,unwrap⟩ := l.unwrap

    let c : ℝ := 3200 * (Fintype.card S.Main + 1)
    have hc : 0 < c := by unfold c; positivity
    refine ⟨4*c,by positivity,?_⟩
    intro n m B K hK
    obtain ⟨A,hA,e,retrieve⟩ := l.retrieve n m B hK
    obtain ⟨U,hU,bounded⟩ := Plate.discord_bound p S (m:ℤ)
    let M := max (100*A) (c/δ)
    have am : 100*A ≤ M := le_max_left ..
    have m1 : 1 ≤ M := by linarith
    refine ⟨l.localize ⁻¹' (Inv.inv '' U), l.localize_homeo.isProperMap.isCompact_preimage
      (hU.image continuous_inv), M, by positivity, e, ?_⟩
    rintro q s x y H R σ hH hR hσ hT ⟨f,hf,f1,fk,fh⟩ ⟨j,hj,j1,jk,jh⟩ xn yn t v ht test
    let X := q.plate f x.string
    let Y := q.plate j y.string
    let d := S.dial t v
    have pow1 := one_le_pow₀ hH (n := e)
    have rM : M ≤ M * H^e := le_mul_of_one_le_right (by positivity) pow1
    have r1 : 1 ≤ R := m1.trans (rM.trans hR)
    have σ1 : σ ≤ 1 := (le_mul_of_one_le_left hσ.le (m1.trans rM)).trans hT
    have lift : 100*(A*H^e) ≤ M*H^e := by rw [← mul_assoc]; gcongr

    have width : A * H^e ≤ R/16 := by linarith only [r1,lift,hR]
    have fee : A * H^e * (100*σ) ≤ 1 := by
      rw [show A * H^e * (100*σ) = (100*(A*H^e))*σ by ring]
      exact (mul_le_mul_of_nonneg_right lift hσ.le).trans hT
    obtain ⟨g,hg⟩ := retrieve (X := X) (Y := Y) xn yn fk jk f1 j1 hH fh jh width
      (by positivity) fee (v := v) ht (pass_test (X := X) (Y := Y) hf hj rfl rfl test)
    have res : X.Evidence Y d m (c*σ/R) g := by
      rw [show c*σ/R = 2 * (((Fintype.card S.Main : ℝ) + 1) * (100*σ)) / (R/16) by
        unfold c; ring]
      exact hg
    have err : c*σ/R ≤ δ := by
      apply (div_le_iff₀ (by positivity : 0<R)).mpr
      calc c*σ ≤ c := mul_le_of_le_one_right hc.le σ1
           _ ≤ M*δ := (div_le_iff₀ hδ).mp (le_max_right ..)
           _ ≤ δ*R := by rw [mul_comm]; gcongr; exact rM.trans hR
    obtain ⟨w,hw,cube⟩ := unwrap (X.discord Y d g)⁻¹ (Y.degree-X.degree) _ (by
      rw [map_inv,toAdd_inv,X.log_discord]
      push_cast; ring) (by
      intro q hq
      rw [map_inv]
      exact Subgroup.inv_mem _ (res.away hq))
      (by rw [inv_inv]; exact res.arch) err

    refine ⟨w,register (X := X) (Y := Y) hf hj rfl rfl hw,?_,?_⟩
    · rwa [mul_assoc 4, mul_div_assoc]
    · change l.localize w.2.1 ∈ Inv.inv '' U
      rw [← l.part_shim w, hw,map_inv]
      exact Set.mem_image_of_mem _ (bounded _ res.here)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
