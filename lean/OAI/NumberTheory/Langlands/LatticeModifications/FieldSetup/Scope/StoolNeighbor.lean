module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shares
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# A writable label

We can fit any label exactly by a writable ink and window with trivial
archimedean component and arbitrarily small local shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Langlands

open Tori Langlands.MGL Filter _root_.Topology _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} [Fit] [HaveLocale]

lemma fresh (l : S.Scope p) (d : AutoSpace S.n F) {U} (hU : U ∈ 𝓝 (1 : l.J)) :
    ∃ h, S.Writable ∅ h ∧ ∃ w : l.Window, w.1 = 1 ∧ w.2.1 ∈ U ∧
      d = l.view (toAuto h) w := by
  let := l.action
  have ok := l.geometry_OK
  let V := {w : l.Window | w.2.1⁻¹ ∈ U}
  have vn : V ∈ 𝓝 1 :=
    (continuous_snd.fst.inv.tendsto (1 : l.Window)) (by simpa)
  have hn : l.view d '' V ∈ 𝓝 d := by
    simpa [ok.view_one] using (ok.openMap d).image_mem_nhds vn
  obtain ⟨x,hx⟩ := toAuto_surjective d
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨_,he,_,⟨γ,rfl⟩,g,hg,rfl⟩ :=
    mem_closure_iff_nhds.mp (Fit.dense _ (Set.singleton_nonempty v.toPlace) x)
      (toAuto ⁻¹' (l.view d '' V)) (continuous_toAuto.tendsto _ (by rw [hx]; exact hn))
  change toAuto (rat γ * g) ∈ l.view d '' V at he
  rw [toAuto_rat_mul] at he
  obtain ⟨⟨a,j,m⟩,hv,e⟩ := he
  have wg : S.Writable ∅ g := fun c _ => hg c.toPlace (by simp)
  refine ⟨_,wg.offset a⁻¹,(1,j⁻¹,m⁻¹),rfl,hv,?_⟩
  rw [toAuto_mul, ← l.viewArch, ← e]
  change d = l.geometry.view (l.geometry.view (l.geometry.view _ _) _) _
  simp only [ok.act]
  simpa [Prod.mk_mul_mk,Prod.mk_one_one] using (ok.view_one d).symm
