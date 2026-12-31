module

public import OAI.NumberTheory.Langlands.ULPlan.ConsoleBasic
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Laws on a filter-large set
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

open scoped Topology

variable {P} {X Y Z : P.cat} {x y z : ∀ i, C i} (a : P.Console X x) (b : P.Console Y y)

namespace Console

theorem take_eq_sub (p : ∀ i, Sb (x i)) :
    a.take p = a.peak.sub (P.sub (P.q a.A) (fun i => (a.side i).sub.symm (p i))) := rfl

theorem take_mono_ae {p q : ∀ i, Sb (x i)} (h : ∀ᶠ i in U.f, p i ≤ q i) : a.take p ≤ a.take q := by
  rw [take_eq_sub, take_eq_sub]
  exact a.peak.sub.monotone (P.sub_mono_ae _ (h.mono fun i hi => (a.side i).sub.symm.monotone hi))

theorem take_congr_ae {p q : ∀ i, Sb (x i)} (h : ∀ᶠ i in U.f, p i = q i) : a.take p = a.take q :=
  le_antisymm (a.take_mono_ae (h.mono fun _ => Eq.le)) (a.take_mono_ae (h.mono fun _ => Eq.ge))

theorem take_eq_ae (p : ∀ i, Sb (x i)) (S : Sb a.A)
    (h : ∀ᶠ i in U.f, (P.eval i).subVia (a.side i) S = p i) :
    a.take p = P.q.subVia a.peak S :=
  (a.take_congr_ae h).symm.trans (a.take_eq _ S fun _ => rfl)

theorem takeMor_eq_map (f : ∀ i, Mor (x i) (y i)) :
    a.takeMor b f = a.peak.inv ≫ₐ P.map (P.q a.A) (P.q b.A)
      (fun i => (a.side i).hom ≫ₐ f i ≫ₐ (b.side i).inv) ≫ₐ b.peak.hom := rfl

theorem takeMor_congr_ae {f g : ∀ i, Mor (x i) (y i)} (h : ∀ᶠ i in U.f, f i = g i) :
    a.takeMor b f = a.takeMor b g := by
  rw [takeMor_eq_map, takeMor_eq_map]
  apply congrArg (fun u => a.peak.inv ≫ₐ u ≫ₐ b.peak.hom)
  apply P.map_congr_ae
  filter_upwards [h] with i hi
  rw [hi]

theorem Sends.unique_ae {a b} {f g : ∀ i, Mor (x i) (y i)} {F G : Mor X Y}
    (hf : Console.Sends (P := P) a b f F) (hg : a.Sends b g G)
    (h : ∀ᶠ i in U.f, f i = g i) : F = G := by
  rw [hf.eq, hg.eq, a.takeMor_congr_ae b h]

end Console

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [TopologicalSpace G]
  {k : ∀ i, Length (C i) G} {L : Length P.cat G}

theorem Transfers.take (h : P.Transfers k L) (p : ∀ i, Sb (x i)) :
    Tendsto (fun i => (k i).sb (p i)) U.f (𝓝 (L.sb (a.take p))) := by
  let q i := (a.side i).sub.symm (p i)
  have hei (i) : (k i).sb (q i) = (k i).sb (p i) := by
    calc
      _ = (k i).sb ((a.side i).sub (q i)) :=
        ((k i).sb_push_monic (a.side i).hom_monic _).symm
      _ = _ := congrArg (k i).sb ((a.side i).sub.apply_symm_apply _)
  have heu : L.sb (a.take p) = L.sb (P.sub (P.q a.A) q) := by
    rw [Console.take_eq_sub]
    exact L.sb_push_monic a.peak.hom_monic _
  rw [heu]
  exact (h.sb (P.q a.A) q).congr hei

end OAI.NumberTheory.Langlands.ULPlan
