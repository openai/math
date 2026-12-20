module
public import OAI.NumberTheory.ShaFiniteness.Fee.Web
public import OAI.NumberTheory.ShaFiniteness.FS.Rank
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Lengths of probe pieces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D : Script} (C : Cabinet D) (s : C.menu)

/-- On this cut, restriction has the expected rank. -/
def Resizes (X : (C.slot s).obj.Cut) : Prop :=
  ∀ (v : C.menu), v.val.Thin s.val →
    len ((C.res s v).map X) = len X * (v.val.width / s.val.width)

theorem len_suffix_inf (t) (X : (C.slot s).obj.Cut) (h : C.Resizes s X) :
    len (C.suffix s t ⊓ X) = len X * Fee.keep C.menu s.val t := by
  rw [suffix, Fee.keep]
  cases hr : Fee.request C.menu s.val t with
  | none => simp
  | some v =>
    dsimp only [Option.elim]
    rw [inf_comm,mul_sub,mul_one,← h v (Fee.request_spec hr).2]
    rw [eq_sub_iff_add_eq, add_comm, Hom.rank]

variable {ι : Type} (b : D.S ⟶ᵢ fixed ι) (t : ι → Option Stamp)

theorem map_web_inf (i) (X) (hi : ((C.slot s).block b i).Stable X) :
    ((C.slot s).block b i).map (C.web s b t ⊓ X) =
      ((C.slot s).block b i).map (C.suffix s (t i) ⊓ X) := by
  have he := ((C.slot s).block_ortho b).sq i
  rw [Hom.map_inf he (C.block_web ..) hi, Hom.map_inf he (C.block_suffix ..) hi,
    C.map_web]

theorem len_map_web_inf (i) (X) (h : SpecAction.Stable D.n (C.slot s).vert X) :
    len (((C.slot s).block b i).map (C.web s b t ⊓ X)) =
      len (C.suffix s (t i) ⊓ X) * (Op.block b i : D.R).rank := by
  rw [C.map_web_inf s b t i X (h (Op.rat_block ..) (Op.pure_block ..))]
  have hs : SpecAction D.n (C.slot s).vert :=
    ⟨(C.slot s).vert_add,(C.slot s).vert_mul,(C.slot s).vert_one⟩
  refine hs.mask_formula ?_ _
  intro A r p
  exact (C.act_suffix s _ (D.rat_lift r)).inf (h r p)

theorem len_web_inf [Fintype ι] (X) (h : SpecAction.Stable D.n (C.slot s).vert X) :
    len (C.web s b t ⊓ X) =
      ∑ i, len (C.suffix s (t i) ⊓ X) * (Op.block b i : D.R).rank := by
  rw [((C.slot s).block_ortho b).len_eq_sum ((C.slot s).sum_block b) (U := C.web s b t ⊓ X)
    (fun i => (C.block_web s b t i).inf (h (Op.rat_block ..) (Op.pure_block ..)))]
  simp_rw [C.len_map_web_inf s b t _ X h]

theorem probe_inf (p : Fee.Probe D) (X)
    (h : ((C.slot s).act p.A).Stable X) :
    C.probe s p ⊓ X =
      ((C.slot s).act p.A).map (C.web s p.block p.thinner ⊓ X) := by
  rw [Hom.map_inf_of_injective (p.bijective_A _).1, h.map_eq (p.bijective_A _).1]
  rfl

theorem len_probe_inf (p : Fee.Probe D) (X)
    (h : ∀ ⦃T : D.Bop⦄, T.Rat → T.Pure → ((C.slot s).act T).Stable X)
    (hr : C.Resizes s X) :
    len (C.probe s p ⊓ X) = len X * p.keep C.menu s.val := by
  rw [C.probe_inf s p X (h p.okA.rat p.okA.pure),
    Hom.len_map_of_injective (p.bijective_A _).1,
    C.len_web_inf s _ _ X (fun _ r p => h (D.rat_lift r) (fun _ => p)),
    Fee.Probe.keep, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [C.len_suffix_inf s _ X hr]
  ring

theorem len_suffix (hr : C.Resizes s ⊤) (t) :
    len (C.suffix s t) = (C.slot s).obj.vol * Fee.keep C.menu s.val t := by
  simpa using C.len_suffix_inf s t ⊤ hr

theorem len_web [Fintype ι] :
    len (C.web s b t) = ∑ i, len (C.suffix s (t i)) * (Op.block b i : D.R).rank := by
  simpa using C.len_web_inf s b t ⊤ (fun _ _ _ => le_top)

theorem len_probe_eq (hr : C.Resizes s ⊤) (p : Fee.Probe D) :
    len (C.probe s p) = (C.slot s).obj.vol * p.keep C.menu s.val := by
  simpa using C.len_probe_inf s p ⊤ (fun _ _ _ => le_top) hr

end OAI.NumberTheory.ShaFiniteness.Cabinet
