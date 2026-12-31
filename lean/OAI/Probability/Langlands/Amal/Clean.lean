module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.Probability.Langlands.Amal.Test
public import OAI.Probability.Langlands.Amal.Pure
public import OAI.Probability.Langlands.Amal.Alg.Zip
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# PP reads used in purity and purification
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal

open scoped Ac

variable {C M : Ac.{0}} [Abel M]

theorem cut_pull_iso {X Y Z X' Y' Z' : M}
    (x : IsoA X X') (y : IsoA Y Y') (z : IsoA Z Z')
    {f : Mor X Z} {g : Mor Y Z} {f' : Mor X' Z'} {g' : Mor Y' Z'}
    (hf : f ≫ₐ z.hom = x.hom ≫ₐ f') (hg : g ≫ₐ z.hom = y.hom ≫ₐ g') :
    x.hom.pull (f'.pull g'.range) = f.pull g.range := by
  rw [← Mor.seq_pull, ← hf, Mor.seq_pull,
    ← y.hom_epic.range_seq, ← hg, Mor.range_seq, z.hom_monic.pull_push]

variable [Measured M]

section
variable {X Y X' Y' : M}

def subRead (p : Sb X) (h : Mor X Y) := (len M).rk (p.incl ≫ₐ h)
def quoRead (p : Sb Y) (h : Mor X Y) := (len M).rk (h ≫ₐ p.proj)

theorem subRead_eq (p : Sb X) (h : Mor X Y) :
    subRead p h = (len M).sb (h.push p) :=
  (len M).rk_incl_seq p h

theorem quoRead_eq (p : Sb Y) (h : Mor X Y) :
    quoRead p h = len M X - (len M).sb (h.pull p) := by
  rw [quoRead, ← (len M).ker_add_rk (h ≫ₐ p.proj), Mor.ker_seq, p.ker_proj,
    add_sub_cancel_left]

theorem subRead_iso (x : IsoA X X') (y : IsoA Y Y')
    {p : Sb X} {p' : Sb X'} {h : Mor X Y} {h' : Mor X' Y'}
    (hp : x.hom.pull p' = p) (hh : h ≫ₐ y.hom = x.hom ≫ₐ h') :
    subRead p h = subRead p' h' := by
  rw [subRead_eq, subRead_eq, ← (len M).sb_push_monic y.hom_monic,
    ← Mor.seq_push, hh, Mor.seq_push, ← hp, x.hom_epic.push_pull]

theorem quoRead_iso (x : IsoA X X') (y : IsoA Y Y')
    {p : Sb Y} {p' : Sb Y'} {h : Mor X Y} {h' : Mor X' Y'}
    (hp : y.hom.pull p' = p) (hh : h ≫ₐ y.hom = x.hom ≫ₐ h') :
    quoRead p h = quoRead p' h' := by
  rw [quoRead_eq, quoRead_eq, (len M).iso x, ← (len M).sb_push_monic x.hom_monic,
    ← hp, ← Mor.seq_pull, hh, Mor.seq_pull, x.hom_epic.push_pull]

end

variable (F : AF C M) {X Y Z U : C}

theorem cut_len (f : Mor X Z) (g : Mor Y Z) :
    (len M).sb (F.preRange f g) =
      (len M).rk (F.map (aid X)) + (len M).rk (F.map g)
        - (len M).rk (F.map (bip.desc f g)) := by
  rw [← (len M).rk_epic_seq (F.bipIso X Y).inv_epic (F.map (bip.desc f g)),
    F.bipIso_desc, F.map_aid, Length.rk_aid, ← (len M).ker_add_rk (F.map f)]
  unfold Length.rk
  rw [bip.range_desc, AF.preRange, Length.sb_pull, inf_comm]
  linarith only [(len M).modular (F.map f).range (F.map g).range]

theorem subRead_cut (f : Mor X Z) (g : Mor Y Z) (h : Mor X U) :
    subRead (F.preRange f g) (F.map h) =
      (len M).sb (F.preRange f g) -
      (len M).sb (F.preRange (bip.lift f h) (bip.lift g 0)) := by
  suffices hcut : F.preRange (bip.lift f h) (bip.lift g 0) =
      F.preRange f g ⊓ (F.map h).ker by
    rw [hcut, subRead_eq, eq_sub_iff_add_eq]
    exact (len M).sb_push_add _ _
  unfold AF.preRange
  rw [← (F.bipIso Z U).hom_monic.pull_push (F.map (bip.lift g 0)).range,
    ← Mor.seq_pull, ← Mor.range_seq, F.bipIso_lift, F.bipIso_lift, F.map_zero]
  ext
  simp [Mor.mem_range]
  intros; exact eq_comm

theorem quoRead_cut (f : Mor X Z) (g : Mor Y Z) (h : Mor U X) :
    quoRead (F.preRange f g) (F.map h) =
      (len M).rk (F.map (aid U)) -
      (len M).sb (F.preRange (h ≫ₐ f) g) := by
  rw [quoRead_eq, F.map_aid, Length.rk_aid, AF.preRange, AF.preRange, F.map_seq, Mor.seq_pull]

end OAI.Probability.Langlands.Amal

/-!
# Cleanliness of environments
-/

namespace OAI.Probability.Langlands.Amal

open scoped Ac

section
variable {C D M : Ac.{0}} [Abel M] [Measured M]
variable {F : AF C M} {H : BiAF C C M}

theorem Pure.product (h : Pure F H) {X X' Y Y' : C}
    (f : Mor X X') (g : Mor Y Y') :
    (len M).rk (H.map f g) = (len M).rk (F.map f) * (len M).rk (F.map g) := by
  have ht := h.sub (aid X') f g
  rw [AF.preRange, AF.preRange, AF.map_aid, F.map_aid, Mor.aid_pull, Mor.aid_pull,
    Length.rk_incl_seq] at ht
  have he : H.map f g = (H.right Y).map f ≫ₐ H.map (aid X') g := by
    change _ = H.map f (aid Y) ≫ₐ _
    rw [← H.map_seq, Mor.seq_aid, Mor.aid_seq]
  rw [he, Length.rk, Mor.range_seq]
  exact ht

/-- Restrict purity (up to natural isomorphisms). -/
theorem Pure.via (h : Pure F H) (i : AF D C) {F' : AF D M} {H' : BiAF D D M}
    (x : AI F' (i.seq F)) (y : BiAI H' (H.pre i i)) : Pure F' H' := by
  have hx {X Y} (f : Mor X Y) : F'.map f ≫ₐ (x.app _).hom =
      (x.app _).hom ≫ₐ F.map (i.map f) := x.natural f
  have hy {X Y Z U} (f : Mor X Y) (g : Mor Z U) :
      H'.map f g ≫ₐ (y.app _ _).hom =
        (y.app _ _).hom ≫ₐ H.map (i.map f) (i.map g) := y.natural f g
  have hl (U) {X Z} (f : Mor X Z) : (H'.right U).map f ≫ₐ (y.app Z U).hom =
      (y.app X U).hom ≫ₐ (H.right (i U)).map (i.map f) := by
    simpa only [i.map_aid] using! hy f (aid U)
  have hr (X) {U V} (k : Mor U V) : H'.map (aid X) k ≫ₐ (y.app _ _).hom =
      (y.app _ _).hom ≫ₐ H.map (aid (i X)) (i.map k) := by
    simpa only [i.map_aid] using hy (aid X) k
  have hc {X Y Z} (f : Mor X Z) (g : Mor Y Z) :
      (len M).sb (F'.preRange f g) = (len M).sb (F.preRange (i.map f) (i.map g)) := by
    unfold AF.preRange
    rw [← (len M).sb_push_monic (x.app X).hom_monic,
      ← cut_pull_iso _ _ _ (hx f) (hx g), (x.app X).hom_epic.push_pull]
  constructor
  · intro X Y Z U V f g k
    rw [hc, rk_iso _ _ (hx k), ← h.sub]
    exact subRead_iso _ _ (cut_pull_iso _ _ _ (hl U f) (hl U g)) (hr X k)
  · intro X Y Z U V f g k
    have hxlen : len M (F' X) = len M (F (i X)) := (len M).iso (x.app X)
    rw [hxlen, hc, rk_iso _ _ (hx k), ← h.quo]
    exact quoRead_iso _ _ (cut_pull_iso _ _ _ (hl V f) (hl V g)) (hr X k)

end

open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ κ
variable (W : World A) (T : Env (Slots Λ κ) W.B)
variable {X Y X' Y' : A}

namespace Env

@[instance_reducible] def weave : BiAF (Alg S A) (Alg S A) W.B :=
  zipBi.post (T.evalAF W.j)

theorem weave_map (f : Arr S X X') (g : Arr S Y Y') :
    (T.weave W).map f g = T.eval W.j (zip f g) := rfl

structure Clean : Prop where
  norm : T.mass = 1
  pure : Pure (T.evalAF W.j) (T.weave W)

theorem rk_place (a : κ → ℕ ↪ ℕ) (f : Arr S X Y) :
    T.rk W (Alg.push (place a) f) = T.rk W f := by
  obtain ⟨p,h⟩ := Alg.place_inner a f
  exact (T.rk_sq W _ _ h).symm

theorem rk_ev (f : Arr S X Y) :
    T.rk W (Alg.push ev f) = T.rk W f := T.rk_place W _ _

theorem rk_od (f : Arr S X Y) :
    T.rk W (Alg.push od f) = T.rk W f := T.rk_place W _ _

theorem rk_zip_aid (f : Arr S X X') (Y : A) :
    T.rk W (zip f (aid (Alg.obj S Y))) = T.rk W f * len A Y := by
  rw [zip, Alg.push_aid, rk_pair_aid, rk_ev]

theorem rk_aid_pair (X : A) (g : Arr S Y Y') :
    T.rk W (pair (aid (Alg.obj S X)) g) = len A X * T.rk W g := by
  rw [mul_comm, ← T.rk_pair_aid W]
  apply T.rk_sq W ((coeff S A).iso (tBraid X Y)) ((coeff S A).iso (tBraid X Y'))
  change _ ≫ₐ atom 1 _ = atom 1 _ ≫ₐ _
  induction g using Alg.ind with
  | add => rw [pair_add, add_pair, Mor.add_seq, Mor.seq_add]; congr 1
  | atom => simp [aid_eq, tBraid_nat]

theorem rk_aid_zip (X : A) (g : Arr S Y Y') :
    T.rk W (zip (aid (Alg.obj S X)) g) = len A X * T.rk W g := by
  rw [zip, Alg.push_aid, rk_aid_pair, rk_od]

namespace Clean

variable {W T}

theorem rk_zip (h : T.Clean W) (f : Arr S X X') (g : Arr S Y Y') :
    T.rk W (zip f g) = T.rk W f * T.rk W g :=
  h.pure.product f g

theorem color {ι : Type} (h : T.Clean W) (i : ι ↪ κ) :
    (T.pull (Slots.color i)).Clean W where
  norm := h.norm
  pure := h.pure.via (Alg.pushAF A (Slots.color i))
    { app := fun _ => .refl _
      natural := by
        intro X Y f
        cases X using objInd; cases Y using objInd
        change (T.pull _).eval W.j f ≫ₐ aid _ = aid _ ≫ₐ T.eval W.j (Alg.push (Slots.color i) f)
        rw [Mor.seq_aid, Mor.aid_seq, eval_push] }
    { app := fun _ _ => .refl _
      natural := by
        intro X X' Y Y' f g
        cases X using objInd; cases Y using objInd
        cases X' using objInd; cases Y' using objInd
        change (T.pull (Slots.color i)).eval W.j (zip f g) ≫ₐ aid _ =
          aid _ ≫ₐ T.eval W.j (zip (Alg.push (Slots.color i) f) (Alg.push (Slots.color i) g))
        rw [Mor.seq_aid, Mor.aid_seq, ← color_zip, eval_push] }

end Clean
end Env

end OAI.Probability.Langlands.Amal

/-!
# Compression: output interface
-/

namespace OAI.Probability.Langlands.Amal

open scoped Ac

/-- Relative to a coefficient category and palette. -/
def Compression (Λ κ : Type) (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop :=
  ∀ (t : Test (Slots Λ κ) A) (u ε : ℝ), 0 < u → u ≤ 1 → 0 < ε →
    ∃ s : Test (Slots Λ κ) A, ∀ (W : World A) (T : Env (Slots Λ κ) W.B),
      T.rk W s.f * u ≤ T.rk W t.f ∧
      (T.Clean W → u ≤ T.rk W t.f → 1 - ε ≤ T.rk W s.f)

end OAI.Probability.Langlands.Amal
