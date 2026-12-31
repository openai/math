module

public import OAI.NumberTheory.Langlands.WireSys.Order
public import OAI.NumberTheory.Langlands.RawPP.Closed.Normal
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.CutsGenerate

/-!
# Normal form and embedding criterion for generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {ι : Type*} {S T : WireSys C} {X : C}

namespace Sub

theorem exists_map_inf [Nonempty ι] (U : ι → S.Sub) {x : S.pred X} (hx : (⨆ i, U i).mem x) :
    ∃ (s : Finset ι) (Y : C) (f : Mor Y X) (p : ι → S.pred Y),
      s.Nonempty ∧ (∀ i, (U i).mem (p i)) ∧ S.map f (s.inf p) = x := by
  rw [toClosed_iSup] at hx
  exact RawPP.Closed.exists_map_inf _ hx

theorem exists_map_inf_finset (U : ι → S.Sub) {s : Finset ι} (hs : s.Nonempty)
    {x : S.pred X} (hx : (⨆ i ∈ s, U i).mem x) :
    ∃ (Y : C) (f : Mor Y X) (p : ι → S.pred Y),
      (∀ i, (U i).mem (p i)) ∧ S.map f (s.inf p) = x := by
  simp only [toClosed_iSup] at hx
  exact RawPP.Closed.exists_map_inf_finset _ hs hx

theorem toClosed_sup (U V : S.Sub) : (U ⊔ V).toClosed = U.toClosed ⊔ V.toClosed := by
  simpa [iSup_bool_eq] using toClosed_iSup (fun b : Bool => if b then U else V)

theorem exists_map_inf_of_sup {U V : S.Sub} {x : S.pred X} (hx : (U ⊔ V).mem x) :
    ∃ (Y : C) (f : Mor Y X) (p q : S.pred Y),
      U.mem p ∧ V.mem q ∧ S.map f (p ⊓ q) = x := by
  rw [toClosed_sup] at hx
  exact RawPP.Closed.exists_map_inf_of_sup hx

end Sub

namespace Emb

variable {R : ι → WireSys C}

/-- Families agree in rank of nonempty finite joint intersections. -/
def Joint (f : ∀ i, (R i).Emb S) (g : ∀ i, (R i).Emb T) : Prop :=
  ∀ (s : Finset ι), s.Nonempty → ∀ {X} (p : ∀ i, (R i).pred X),
    rk (s.inf fun i => f i (p i)) = rk (s.inf fun i => g i (p i))

theorem rk_finset_inf_app (f : S.Emb T) (s : Finset ι) (p : ι → S.pred X) :
    rk (s.inf fun i => f (p i)) = rk (s.inf p) := by
  rw [← f.app_finset_inf, rk_app]

variable {f : ∀ i, (R i).Emb S} {g : ∀ i, (R i).Emb T}

theorem joint_of_extension (F : S.Emb T) (h : ∀ i, F.comp (f i) = g i) : Joint f g := by
  intro s _ X p
  simp_rw [← h, comp_app]
  exact (F.rk_finset_inf_app _ _).symm

theorem Joint.exists_extension [Nonempty ι] (h : Joint f g)
    (hf : (⨆ i, (f i).range) = ⊤) :
    ∃ F : S.Emb T, ∀ i, F.comp (f i) = g i := by
  have ht : (⨆ i, (f i).toHom.range) = ⊤ := by
    change (⨆ i, (f i).range.toClosed) = ⊤
    rw [← Sub.toClosed_iSup, hf]
    rfl
  obtain ⟨F, hr, hF⟩ := PP.exists_extension_joint (T := T.toRankPP) S.len _
    (fun i => (g i).toHom) ht h
  have hc : S.ten.Compat T.ten F := by
    intro Y
    let V := ((F.pull (tRight Y)).comp (S.ten.cylHom Y)).eqLocus ((T.ten.cylHom Y).comp F)
    have k : ⊤ ≤ V := by
      rw [← ht]
      refine iSup_le fun i => ?_
      rintro X _ ⟨p, rfl⟩
      change F (S.ten.cyl Y (f i p)) = T.ten.cyl Y (F (f i p))
      rw [← app_cyl, hF, hF, app_cyl]
    exact fun _ _ => k trivial
  exact ⟨⟨F, hc, hr⟩, fun i => ext (hF i)⟩

/-- Corestrict to a subsystem containing the range. -/
def into (f : S.Emb T) (V : T.Sub) (h : f.range ≤ V) : S.Emb V.sys :=
  V.lift f fun p => h (f.app_mem_range p)

@[simp] theorem incl_into (f : S.Emb T) (V : T.Sub) (h : f.range ≤ V) (p : S.pred X) :
    V.incl (f.into V h p) = f p := rfl

@[simp] theorem image_range_into (f : S.Emb T) (V : T.Sub) (h : f.range ≤ V) :
    V.incl.image (f.into V h).range = f.range :=
  (range_comp ..).symm

theorem incl_image_iSup_range_into (U : S.Sub) (hu : ∀ i, (f i).range ≤ U) :
    U.incl.image (⨆ i, ((f i).into U (hu i)).range) = ⨆ i, (f i).range := by
  simp only [image_iSup, image_range_into]

theorem Joint.into (h : Joint f g) (U : S.Sub) (hu : ∀ i, (f i).range ≤ U) :
    Joint (fun i => (f i).into U (hu i)) g := by
  intro s hs X p
  rw [← U.incl.rk_finset_inf_app]
  exact h s hs p

theorem Joint.exists_extension_iSup [Nonempty ι] (h : Joint f g) :
    ∃ F : (⨆ i, (f i).range).sys.Emb T, ∀ i,
      F.comp ((f i).into _ (le_iSup (fun k => (f k).range) i)) = g i := by
  let U := ⨆ i, (f i).range
  have hu (i : ι) : (f i).range ≤ U := le_iSup (fun k => (f k).range) i
  refine (h.into U hu).exists_extension (top_unique ?_)
  rw [← U.incl.image_le_image_iff, image_top, incl_image_iSup_range_into, range_incl]

end Emb
end OAI.NumberTheory.Langlands.WireSys
