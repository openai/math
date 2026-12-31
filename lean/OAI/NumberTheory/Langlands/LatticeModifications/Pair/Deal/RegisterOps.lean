module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Mesh
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyStage
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Swapping, copying and crediting registers

Part of checking session data from the registers on refining meshes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

open scoped Ac

theorem price_pull {C : Ac} [Abel C] [Measured C] {X Y : C} (f : Mor X Y) (U : Sb Y) :
    len C (f.range ⊔ U).quot = len C U.quot - len C (f.pull U).quot := by
  rw [sup_comm]
  let l := len C
  have k : l.sb f.ker + l.sb f.range = l X := l.ker_add_rk f
  linarith [l.modular U f.range, l.sb_pull f U, l.sb_add_quot U,
    l.sb_add_quot (U ⊔ f.range), l.sb_add_quot (f.pull U)]

theorem price_pull_iso {C : Ac} [Abel C] [Measured C] {X Y : C} (e : IsoA X Y) (U : Sb Y) :
    len C (e.hom.pull U).quot = len C U.quot := by
  have hp := price_pull e.hom U
  rw [e.hom_epic.range, top_sup_eq] at hp
  linarith [(len C).sb_add_quot (⊤ : Sb Y), (len C).sb_top Y]

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {Ω : M} (d : Deal x y M) (g : Booth x) (b : Booth y) {bank : Bank S}

theorem deficit_swap (p : Finpartition Ω) (i j) :
    d.swap.deficit j i p = d.deficit i j p := by
  simp only [deficit, swap, price_pull_iso]

theorem pad_swap (p : Finpartition Ω) :
    d.swap.pad b g p = (d.pad g b p).swap := by
  unfold pad Pad.swap
  exact congrArg (Pad.mk _) (funext fun _ => funext fun _ => mask_swap ..)

variable {g b} (hg : g.Good) (hb : b.Good)
include hg hb

theorem error_swap (p : Finpartition Ω) :
    d.swap.error b g p = d.error g b p := by
  have := hg.projects.ok.finite
  have := hb.projects.ok.finite
  let := Fintype.ofFinite g.Label
  let := Fintype.ofFinite b.Label
  simp only [error, deficit_swap, finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

theorem session_swap (π : ℕ → Finpartition Ω) :
    d.swap.session b g bank π = (d.session g b bank π).swap := by
  simp only [session, Session.swap, pad_swap, error_swap d hg hb]

variable {d}

theorem Fine.swap {π : ℕ → Finpartition Ω} (h : d.Fine g b π) :
    d.swap.Fine b g π := by
  simpa only [Fine, error_swap d hg hb] using h

omit hg hb

variable (hd : d.Good bank)
include hd

namespace Good

theorem near {p q : Finpartition Ω} (i j)
    (f : q.parts → p.parts) (hf : ∀ a : q.parts, (a : M) ≤ f a)
    {e} (he : d.deficit i j p ≤ e) :
    Near (x.wire i ◁ₐ y.wire j ◁ₐ regCopy S f) (d.mask i j p) (d.mask i j q) e where
  pull := by simpa [Length.sbDist, mask_pull hd.toProper i j f hf] using (hd.deficit_nonneg i j p).trans he
  epi := by
    rw [price_pull, mask_pull hd.toProper i j f hf, mask_codim, mask_codim]
    apply le_trans _ he
    exact sub_le_sub_right (sub_nonneg.mp (hd.deficit_nonneg _ _ _)) _

include hg hb in
theorem pad_copies {p q : Finpartition Ω} (h : q ≤ p) {e} (he : d.error g b p ≤ e) :
    (d.pad g b p).Copies (d.pad g b q) e := by
  have (a : q.parts) : ∃ b : p.parts, (a : M) ≤ b := by
    obtain ⟨b, hb, le⟩ := h a.prop
    exact ⟨⟨b, hb⟩, le⟩
  choose f hf using this
  exact ⟨regCopy S f, fun i j =>
    hd.near _ _ f hf ((hd.deficit_le_error hg hb i j p).trans he)⟩

include hg hb in
theorem copies {π : ℕ → Finpartition Ω} (h : d.Fine g b π) :
    (d.session g b bank π).Copies :=
  fun _ _ le => hd.pad_copies hg hb (h.1 le) (le_add_of_nonneg_right (hd.error_nonneg _))

theorem mask_bank (i j) (p : Finpartition Ω) : bank (d.mask i j p) 0 := by
  refine meet_induction _ (fun U => bank U 0) (hd.closed.top _ _)
    (fun _ _ => hd.closed.inf) (fun _ => ?_)
  exact hd.closed.pull _ _ (hd.credit ..)

theorem pad_credit (p : Finpartition Ω) :
    (d.pad g b p).Credit bank (d.error g b p) :=
  fun _ => ⟨0, hd.error_nonneg _, hd.mask_bank ..⟩

/-- Size bound by mask degree. -/
theorem pad_size (p : Finpartition Ω) :
    (d.pad g b p).size ≤ d.mass g.box b.box Ω := by
  change len S (d.mask g.box b.box p).quot ≤ _
  rw [mask_codim]
  exact sub_nonneg.mp (hd.deficit_nonneg ..)

end Good


omit hd

/-! ## Register kernel -/

private theorem enterKernel {C : Ac} [Abel C] {V X : C} {K : M → Sb V} {r : M → Mor V X}
    (h : Contrib Ω K r) (p : Finpartition Ω) (hl : (h.leg p).Monic)
    (B : BiproData (fun _ : p.parts => V)) (f : Mor B.obj X)
    (hf : ∀ i : p.parts, B.incl i ≫ₐ f = r i) :
    f.ker = meet (fun i => (B.proj i).pull (K i)) := by
  let q := B.iso.hom ≫ₐ bipro.map (fun i : p.parts => (K i).proj)
  have e : f = q ≫ₐ h.leg p := B.ext_out fun i => by
    rw [hf, ← h.send_leg_part i.prop, ← Mor.seq_assoc, Stage.send_part]
    simp only [q, ← Mor.seq_assoc, B.incl_iso_hom, bipro.incl_map]
  rw [e, Mor.ker_seq, hl.ker, Mor.pull_bot]
  refine (biproKer (biproData _) q).trans ?_
  refine congrArg meet (funext fun i => ?_)
  change (q ≫ₐ bipro.proj _ _).ker = _
  simp only [q, Mor.seq_assoc, bipro.map_proj]
  rw [← Mor.seq_assoc, B.iso_hom_proj, Mor.ker_seq, Sb.ker_proj]

namespace Offered

variable {j} {u : d.OfferAt j}
section
variable [LengthComplete x.coeff] (hx : x.real.Scales 1) (hp : d.Proper)
include hx hp

theorem kernel_of (hu : d.Offered Ω u) (p : Finpartition Ω) (i) :
    ((x.atom i).output (u.enter p).arrow).ker = x.real.sub (d.mask i j p) := by
  have hl : ((hu.assembly i).leg p).Monic := by
    apply (hu.assembly i).leg_monic
    constructor
    · simp [hp.bot]
    · intro a b
      rw [hp.sup, hx.exact.sub_inf]
  let B := x.real.mapBipro ((tLeft (x.wire i)).mapBipro (regData (y.wire j) p.parts))
  simp only [mask, sub_meet hx.exact, hx.exact.sub_pull]
  exact enterKernel _ p hl B _ ((x.atom i).output_enter u p)

theorem coker_of (hu : d.Offered Ω u) (p : Finpartition Ω) (i) :
    len x.coeff ((x.atom i).output (u.enter p).arrow).range.quot = d.deficit i j p := by
  set f := (x.atom i).output (u.enter p).arrow
  have h : (len x.coeff).rk f + len x.coeff f.range.quot = d.mass i j Ω :=
    ((len _).sb_add_quot _).trans (hu.assembly i).attains
  unfold deficit
  rw [← mask_codim, ← Good.sub_price hx, ← hu.kernel_of hx hp]
  exact eq_sub_of_add_eq' ((congrArg (· + _) ((len _).rk_eq_quot_ker f).symm).trans h)

end

include hd

theorem kernel (hu : d.Offered Ω u) (p : Finpartition Ω) (i) :
    ((x.atom i).output (u.enter p).arrow).ker = x.real.sub (d.mask i j p) := by
  have := hd.left_complete
  exact hu.kernel_of hd.left.scale hd.toProper p i

theorem coker (hu : d.Offered Ω u) (p : Finpartition Ω) (i) :
    len x.coeff ((x.atom i).output (u.enter p).arrow).range.quot = d.deficit i j p := by
  have := hd.left_complete
  exact hu.coker_of hd.left.scale hd.toProper p i

end Offered

theorem registerAPI : RegisterAPI where
  registered hx hp hl := {
    assembly := fun hu i p => ⟨hu.kernel_of hx hp p i, hu.coker_of hx hp p i⟩
    nonneg := fun i j => Good.deficit_nonneg_of hx hl i j
    total := fun i j _ => Good.tendsto_deficit_of hx hl i j
  }

/-! ## Good sessions -/

include hd hg hb

theorem Offered.pad_partial {j} {u : d.OfferAt (b.idx j)} (hu : d.Offered Ω u)
    (p : Finpartition Ω) :
    g.station.Partial ((d.pad g b p).col j) (u.enter p) (d.error g b p) where
  epi i := le_trans (hu.coker hd p _).le (hd.deficit_le_error hg hb ..)
  mask i := by
    change (len x.coeff).sbDist (x.real.sub (d.mask _ _ _))
      ((x.atom _).output (u.enter p).arrow).ker ≤ _
    rw [hu.kernel hd]
    simpa [Length.sbDist] using hd.error_nonneg (g := g) (b := b) p
  pos i := hu.pos _

namespace Good

theorem pad_positive (p : Finpartition Ω) :
    (d.pad g b p).Positive (d.error g b p) := by
  intro j
  obtain ⟨u, hu⟩ := hd.lifts (b.idx j) Ω
  exact ⟨_, hu.pad_partial hg hb hd p⟩

theorem pad_ok (p : Finpartition Ω) :
    (d.pad g b p).Ok bank (d.error g b p) where
  nonneg := hd.error_nonneg _
  left := hd.pad_positive hg hb p
  right := by rw [← pad_swap, ← error_swap d hg hb]; exact hd.swap.pad_positive hb hg p
  credit := hd.pad_credit _
  swap_credit := by rw [← pad_swap, ← error_swap d hg hb]; exact hd.swap.pad_credit _

theorem session_good {π : ℕ → Finpartition Ω} (h : d.Fine g b π) :
    (d.session g b bank π).Good where
  left := hg
  right := hb
  ok _ := hd.pad_ok hg hb _
  zero := h.2
  copies := hd.copies hg hb h
  copies' := by rw [← session_swap d hg hb]; exact hd.swap.copies hb hg (h.swap hg hb)

end Good

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
