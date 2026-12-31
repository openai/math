module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power.HallPower
public import OAI.NumberTheory.Langlands.BenchLiberate
import OAI.NumberTheory.Langlands.HallShift
import OAI.NumberTheory.Langlands.NormalizeHall
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation
import Mathlib.Tactic.Linarith

/-!
# Inversion: a single pencil

`obstruction`: if all unit columns give small rank then there is
an obstruction to spanning, a large passive trim also giving small
rank. Proof for passive pencils uses Rotor Hall in the opposite direction
and opening/closing carriers. Then covers and opening reduce the general
case to this.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)
variable {X Y Z E P : B.N} {W A : H.C} {δ : ℝ}

/-- Hypotheses for inversion. -/
structure Ready : Prop where
  coherent : w.T.Coherent
  cover (W : H.C) : ∃ (X : B.N) (q : Mor (e.eval X) W), q.Epic
  cocover (Z : H.C) : ∃ (X : B.N) (i : Mor Z (e.eval X)), i.Monic
  rich : e.Rich
  spread : B.HasSpread
  supply : Spigot.Supply B.rank

def Thin (f : Mor (w.T W Y) A) (δ : ℝ) : Prop :=
  ∀ a : Mor (e.eval (tUnit B.N)) W,
    (len H.C).rk (w.T.map a (aid Y) ≫ₐ f) ≤ δ

def Trimmed (f : Mor (w.T W Y) A) (d : ℝ) (E : B.N) : Prop :=
  ∃ (P : B.N) (p : Mor P (Y ⊗ₒ E)),
    len H.C (e.eval (Y ⊗ₒ E)) - (len H.C).rk (e.eval.map p) ≤ d ∧
    (len H.C).rk (w.T.insert p f) ≤ d

private theorem can_open (r : Ready w) (a : Mor (e.eval X) (e.eval Z)) :
    ∃ (E : B.N) (u : IsoA (e.eval (tUnit B.N)) (e.eval E)) (p : Mor (X ⊗ₒ E) (Z ⊗ₒ E)),
      B.rank E = 1 ∧ e.eval.map p = e.active.openR u a := by
  obtain ⟨g,rfl⟩ := r.rich.onto a
  obtain ⟨E,u,h,_,p,hp⟩ := Bench.HasSpread.one r.spread B.S.bank_top (B.s.supports_top g)
  exact ⟨_,_,_, h, (congrArg e.map hp).trans (e.map_openR u g)⟩

private theorem unit_active (e : B.Eye H) (h : B.rank E = 1) :
    Nonempty (IsoA (e.eval (tUnit B.N)) (e.eval E)) :=
  (B.iso (B.rank_unit.trans h.symm)).map e.view.iso

private theorem via_rotor (f : Mor (X ⊗ₒ Y) Z) (hf : Thin w (w.interp f) δ)
    {v : Spigot X} (hv : v.Rotor B.rank) :
    (len H.C).rk (w.T.insert v.val (w.interp ((tBraid ..).hom ≫ₐ f))) ≤ δ := by
  obtain ⟨u⟩ := unit_active e hv.rank
  let a := u.hom ≫ₐ e.eval.map v.val ≫ₐ (e.active.addIso u X).inv
  rw [← w.rk_turn u f (a := a) u (by simp [a])]
  exact hf a

private theorem map_seq {W A Z : H.C} (p : Mor W A) (q : Mor A Z) (X : B.N) :
    w.T.map (p ≫ₐ q) (aid X) = w.T.map p (aid X) ≫ₐ w.T.map q (aid X) :=
  (w.T.right X).map_seq ..

-- From a small rotor value to an active large trim, closing the Hall carrier.
private theorem via_hall (r : Ready w) (f : Mor (X ⊗ₒ Y) Z) (hd : 0 < δ)
    {v : Spigot Y} (hv : v.Rotor B.rank)
    (ht : (len H.C).rk (w.T.insert v.val (w.interp f)) ≤ δ) :
    ∃ (P : B.N) (a : Mor (e.eval P) (e.eval X)),
      len H.C (e.eval X) - (len H.C).rk a ≤ 2*δ ∧
      (len H.C).rk (w.T.map a (aid Y) ≫ₐ w.interp f) ≤ 2*δ := by
  obtain ⟨E,U,V,hE,h,l⟩ := w.hall_unit r.coherent hv (w.interp f) hd
  obtain ⟨u⟩ := unit_active e hE
  obtain ⟨P,q,hq⟩ := r.cover U.obj
  let ℓ := len H.C
  let a := (q ≫ₐ U.incl) ≫ₐ (w.pop u X).inv
  refine ⟨P,a,?_,?_⟩
  · rw [ℓ.iso (w.pop u X)]
    dsimp only [a]
    rw [ℓ.rk_seq_monic _ (w.pop ..).inv_monic, ℓ.rk_epic_seq hq, ℓ.rk_incl]
    have : 0 ≤ ℓ.sb V := ℓ.nonneg _
    linarith only [this, ht, l]
  · suffices ℓ.rk (w.T.map a (aid Y) ≫ₐ w.interp f) ≤ ℓ.sb V by
      linarith only [this, ht, l, ℓ.sb_le U]
    have ap : a ≫ₐ (w.pop u X).hom = q ≫ₐ U.incl := by simp [a]
    rw [← ℓ.rk_seq_monic _ (w.pop u Z).hom_monic, Mor.seq_assoc, ← w.closing,
        ← raₐ% map_seq, ap, map_seq, Mor.seq_assoc]
    refine (ℓ.rk_seq_le_right ..).trans (ℓ.sb_mono ?_)
    rw [Mor.range_seq]
    exact h

private theorem passive_case (r : Ready w) (hd : 0 < δ) (f : Mor (X ⊗ₒ Y) Z)
    (ht : Thin w (w.interp f) δ) :
    ∃ E : B.N, B.rank E = 1 ∧ Trimmed w (w.interp f) (2*δ) E := by
  obtain ⟨v,hv⟩ := r.supply X
  obtain ⟨P,a,ha,hl⟩ := via_hall w r _ hd hv (via_rotor w f ht hv)
  obtain ⟨E,u,p,hE,hp⟩ := can_open w r a
  have ap : a ≫ₐ (e.active.addIso u Y).hom =
      (e.active.addIso u P).hom ≫ₐ e.eval.map p := by rw [hp, Active.via_openR]
  refine ⟨E,hE,_,p,?_,?_⟩
  · rwa [← (len H.C).iso (e.active.addIso u Y),
         ← (len H.C).rk_epic_seq (e.active.addIso u P).hom_epic, ← ap,
         (len H.C).rk_seq_monic _ (e.active.addIso ..).hom_monic]
  · rwa [w.rk_turn u _ _ ap, raₐ% tSymmetry] at hl

-- Represent any pencil passively up to a change of basis (using covers
-- instead of isomorphisms as necessary).
private theorem present (r : Ready w) (f : Mor (w.T W Y) A) :
    ∃ (X Z : B.N) (g : Mor (X ⊗ₒ Y) Z)
      (q : Mor (e.eval X) W) (i : Mor A (e.eval Z)),
      q.Epic ∧ i.Monic ∧ w.interp g = w.T.map q (aid Y) ≫ₐ f ≫ₐ i := by
  obtain ⟨X,q,hq⟩ := r.cover W
  obtain ⟨Z,i,hi⟩ := r.cocover A
  obtain ⟨E,u,p,_,hp⟩ := can_open w r
    ((w.move X Y).inv ≫ₐ w.T.map q (aid Y) ≫ₐ f ≫ₐ i)
  refine ⟨_,_, Active.tailShift .. ≫ₐ p,
          (e.active.addIso u X).inv ≫ₐ q, i ≫ₐ (e.active.addIso u Z).hom,
          (e.active.addIso ..).inv_epic.seq hq, hi.seq (e.active.addIso ..).hom_monic, ?_⟩
  have h : (w.T.map (e.active.addIso u X).hom (aid Y)).IsIso :=
    (w.T.right Y).map_isIso (e.active.addIso ..).hom_isIso
  apply h.cancel_left.mp
  rw [w.opened u hp, ← raₐ% map_seq, IsoA.hom_inv_seq]
  simp only [Mor.seq_assoc, IsoA.hom_inv_seq]

/-- If every unit column gives small rank, then there is an obstruction
to spanning: some large passive trim also gives small rank. -/
theorem obstruction (r : Ready w) (hd : 0 < δ)
    (f : Mor (w.T W Y) A) (ht : Thin w f δ) :
    ∃ E : B.N, B.rank E = 1 ∧ Trimmed w f (2*δ) E := by
  obtain ⟨X,Z,g,q,i,hq,hi,hg⟩ := present w r f
  have ht' : Thin w (w.interp g) δ := by
    intro a
    rw [hg, ← raₐ% map_seq, ← Mor.seq_assoc _ f i, (len H.C).rk_seq_monic _ hi]
    exact ht _
  obtain ⟨E,hE,P,p,hp,h⟩ := passive_case w r hd g ht'
  refine ⟨E,hE,P,p,hp,?_⟩
  have qp : (w.T.map q (aid P)).Epic := (w.scales P).exact.map_epic hq
  have ie : (w.T.map i (aid E)).Monic := (w.scales E).exact.map_monic hi
  have ins : w.T.insert p (w.T.map q (aid Y) ≫ₐ f ≫ₐ i) =
      w.T.map q (aid P) ≫ₐ w.T.insert p f ≫ₐ w.T.map i (aid E) :=
    w.T.semi.insert_comp ..
  rwa [hg, ins, (len H.C).rk_epic_seq qp, (len H.C).rk_seq_monic _ ie] at h

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion
