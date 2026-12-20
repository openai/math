module
public import OAI.NumberTheory.ShaFiniteness.Fee.Value

/-!
# Suffix and probe cut algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D : Script} (C : Cabinet D) (s : C.menu)
variable {ι : Type} (b : D.S ⟶ᵢ fixed ι) (t : ι → Option Stamp)

theorem suffix_cases (t : Option Stamp) :
    C.suffix s t = ⊤ ∨ ∃ v : C.menu, v.val.Thin s.val ∧ C.suffix s t = (C.res s v).ker := by
  rw [suffix]
  cases h : Fee.request C.menu s.val t with
  | none => exact .inl rfl
  | some v => exact .inr ⟨_,(Fee.request_spec h).2,rfl⟩

theorem act_suffix (t) {A : D.Bop} (h : A.Rat) :
    ((C.slot s).act A).Stable (C.suffix s t) := by
  rcases C.suffix_cases s t with e | ⟨v,hv,e⟩
  · exact e.symm ▸ Hom.Stable.top
  · rw [e, ← Hom.comap_bot]
    exact Hom.Stable.bot.comap (C.res_act hv h).symm

theorem block_suffix (i : ι) (v) :
    ((C.slot s).block b i).Stable (C.suffix s v) :=
  C.act_suffix s v (D.rat_lift (Op.rat_block ..))

theorem stable_suffix (t) : (C.slot s).Stable (C.suffix s t) :=
  fun _ _ => C.act_suffix s t (D.rat_lift (D.rat_pow ..))

theorem split_suffix (t) : (C.slot s).Split (C.suffix s t) :=
  fun _ => C.act_suffix s t (D.rat_proj _)

theorem row_le_web (i) :
    ((C.slot s).block b i).map (C.suffix s (t i)) ≤ C.web s b t :=
  le_iSup (fun i => ((C.slot s).block b i).map (C.suffix s (t i))) i

theorem map_web (i) :
    ((C.slot s).block b i).map (C.web s b t) =
      ((C.slot s).block b i).map (C.suffix s (t i)) :=
  ((C.slot s).block_ortho b).map_iSup_map _ i

theorem block_web (i) :
    ((C.slot s).block b i).Stable (C.web s b t) := by
  rw [Hom.Stable,C.map_web]
  exact C.row_le_web ..

theorem mem_web [Finite ι] (x) :
    x ∈ C.web s b t ↔ ∀ i, (C.slot s).block b i x ∈ C.suffix s (t i) := by
  constructor
  · intro hx i
    have hi := C.block_suffix s b i (t i)
    rw [Hom.Stable, ← C.map_web] at hi
    exact Hom.map_le.mp hi hx
  · intro h
    let := Fintype.ofFinite ι
    rw [← Hom.one_apply x, ← (C.slot s).sum_block b, Hom.sum_apply]
    apply (C.web s b t).sg.sum_mem
    intro i _
    refine C.row_le_web s b t i (Hom.mem_map.mpr ⟨_,h i,?_⟩)
    rw [← Hom.mul_apply, ((C.slot s).block_ortho b).sq]

theorem web_mono {t t' : ι → Option Stamp} (h : ∀ i, C.suffix s (t i) ≤ C.suffix s (t' i)) :
    C.web s b t ≤ C.web s b t' :=
  iSup_mono fun i => Hom.map_mono _ (h i)

theorem stable_web : (C.slot s).Stable (C.web s b t) :=
  BAction.Stable.iSup (fun _ => (C.stable_suffix s _).map (D.rat_lift (Op.rat_block ..)))

theorem split_web : (C.slot s).Split (C.web s b t) :=
  BAction.Split.iSup (fun _ => (C.split_suffix s _).map (D.rat_lift (Op.rat_block ..)))

variable (p : Fee.Probe D)

theorem stable_probe : (C.slot s).Stable (C.probe s p) :=
  (C.stable_web s _ _).map p.okA.rat

theorem split_probe : (C.slot s).Split (C.probe s p) :=
  (C.split_web s _ _).map p.okA.rat

theorem probe_eq_comap :
    C.probe s p = ((C.slot s).act p.B).comap (C.web s p.block p.thinner) := by
  ext x
  rw [probe, Hom.mem_map, Hom.mem_comap]
  exact ⟨by
    rintro ⟨y,h,rfl⟩
    rwa [← Hom.mul_apply, p.comp_BA, Hom.one_apply],
    fun h => ⟨_,h,by rw [← Hom.mul_apply, p.comp_AB, Hom.one_apply]⟩⟩

theorem len_probe : len (C.probe s p) = len (C.web s p.block p.thinner) :=
  Hom.len_map_of_injective (p.bijective_A _).1 _

end OAI.NumberTheory.ShaFiniteness.Cabinet
