module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Viewer
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Total
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Insert
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize

/-!
# Coupons for every spectator from the unit coupon
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Display

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {y : Hall S} {b : Booth y} {c : Cut b}

def patch (c : Cut b) (s : S) (l : b.Label) :=
  ((y.atom (b.idx l)).run s).hom.push (y.real.sub (c.pad l s))

def Available (c : Cut b) (s : S) : Prop :=
  ∃ Z, ∃ f : Mor Z (y.w s), b.screen.grid.Mono f ∧
    ∀ l, ((b.screen.view l).map f).range = patch c s l

variable {s s' : S}

theorem patch_move (good : b.Good) (l : b.Label) (g : Mor s s') :
    ((b.screen.view l).map (y.w.map g)).push (patch c s l) ≤ patch c s' l := by
  let v := y.atom (b.idx l)
  have nat : y.real.map (v.wire ◁ₐ g) ≫ₐ (v.run s').hom =
      (v.run s).hom ≫ₐ (b.screen.view l).map (y.w.map g) := v.compare.natural g
  have scale : y.real.Scales 1 := good.scale
  rw [patch, patch, ← Mor.seq_push, ← nat, Mor.seq_push, ← scale.exact.sub_push]
  exact Mor.push_mono _ (AF.sub_mono _ (pad_preserved _ g _))

theorem total (good : b.Good) (w : b.screen.grid.Welcomes) (h : Available c s)
    {I : Type} [Fintype I] (p : I → Mor s s') (j : I → Mor s' s)
    (e : ∑ i, j i ≫ₐ p i = aid s') : Available c s' := by
  obtain ⟨_,_,m,r⟩ := h
  refine via_total good.projects.good w m (good.pos s') r
    (fun i => y.w.map (p i)) (fun i => y.w.map (j i)) ?_
    (fun l _ => patch_move good l _) (fun l _ => patch_move good l _)
  simp only [← AF.map_seq, ← AF.map_sum, e, AF.map_aid]

theorem pass (good : b.Good) (h : Available c s) (e : IsoA (y.w s) (y.w s'))
    (he : ∀ l, ((b.screen.view l).map e.hom).push (patch c s l) = patch c s' l) :
    Available c s' := by
  obtain ⟨_,f,m,r⟩ := h
  refine ⟨_, f ≫ₐ e.hom, m.seq ⟨good.pos _, good.pos _, fun l =>
    ((b.screen.view l).iso e).hom_monic⟩, fun l => ?_⟩
  rw [AF.map_seq, Mor.range_seq, r, he]

variable [TensorMeasured S]

theorem battery (good : b.Good) {B : S} (hB : len S B = 1) :
    Available c (B ⊗ₒ s) ↔ Available c s := by
  let e := y.insert B s hB
  have he (l) : ((b.screen.view l).map e.hom).push (patch c (B ⊗ₒ s) l) = patch c s l := by
    have eq : c.pad l (B ⊗ₒ s) = amp B (c.pad l s) := by
      rw [amp_eq]
      exact (cross_sub_l ..).symm
    apply ((y.atom (b.idx l)).run s).inv_monic.push_injective
    rw [patch, patch, eq, ← Mor.seq_push _ ((y.atom _).run s).inv,
      ← Mor.seq_push, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
    exact good.insert l B s hB _
  refine ⟨fun h => pass good h e he, fun h => pass good h e.symm fun l => ?_⟩
  rw [← he, ← Mor.seq_push, ← AF.map_seq]
  change ((b.screen.view l).map (e.hom ≫ₐ e.inv)).push _ = _
  rw [IsoA.hom_inv, AF.map_aid, Mor.aid_push]

variable [AllLengths S]

theorem small (good : b.Good) (w : b.screen.grid.Welcomes) (h : Available c (tUnit S))
    (hs : len S s ≤ 1) : Available c s := by
  obtain ⟨D,hD⟩ := AllLengths.exists_len (C := S) _ (sub_nonneg.mpr hs)
  have B : len S (bip s D) = 1 := by rw [Length.bip,hD,add_sub_cancel]
  let e := tRUnit (bip s D)
  exact total good w ((battery good B).mpr h)
    (fun _ : Unit => e.hom ≫ₐ bip.fst)
    (fun _ => bip.inl ≫ₐ e.inv)
    (by rw [Fintype.sum_unique, Mor.seq_assoc, IsoA.inv_hom_seq, bip.inl_fst])

theorem expand (good : b.Good) (w : b.screen.grid.Welcomes) (h : Available c (tUnit S))
    (s : S) : Available c s := by
  obtain ⟨n,hn⟩ := exists_nat_gt (len S s)
  have pos : (0:ℝ) < n := lt_of_le_of_lt ((len S).nonneg s) hn
  obtain ⟨B,hB⟩ := AllLengths.exists_len (C := S) _ (inv_nonneg.mpr pos.le)
  have base : Available c (B ⊗ₒ s) := small good w h (by
    rw [len_tObj,hB,inv_mul_le_iff₀ pos,mul_one]
    exact hn.le)
  let F (_ : Fin n) := B
  have battery_cost : len S (bipro F) = 1 := by simp [Length.apply_bipro,F,hB,pos.ne']
  apply (battery good battery_cost).mp
  refine total good w base (fun i => (tRight s).map (bipro.incl F i))
    (fun i => (tRight s).map (bipro.proj F i)) ?_
  simp only [← AF.map_seq]
  rw [← AF.map_sum, bipro.total, AF.map_aid]
  rfl

public theorem expand_enclosure
    (good : b.Good) (w : b.screen.grid.Welcomes)
    {Z} {f : Mor Z (y.w (tUnit S))} (h : encloses c (tUnit S) f)
    (s : S) : ∃ W, ∃ g : Mor W (y.w s), encloses c s g := by
  have a : Available c (tUnit S) :=
    ⟨_, f, h.1, fun l => by rw [patch, ← h.2, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]⟩
  obtain ⟨_,g,m,r⟩ := expand good w a s
  exact ⟨_, g, m, fun l => by rw [r, patch, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]⟩

open Party
section
variable {C : Ac} {I : Type} [Finite I] {X : I → C}

theorem component (h : IsZeroA (bipro X)) (i) : IsZeroA (X i) := by
  change aid _ = 0
  rw [← bipro.incl_proj, h.eq_from (bipro.proj X i), Mor.seq_zero]

theorem entry [Abel C] {A : C} {r : Rack A X} {U : Sb A}
    {V W : ∀ i, Sb (X i)} (v : Fans r U V) (w : Fans r U W) (i) : V i = W i := by
  have e := v.iso.symm.trans w.iso
  exact le_antisymm (Sb.prodPi_le_prodPi.mp e.le i) (Sb.prodPi_le_prodPi.mp e.ge i)

end

omit [TensorMeasured S] [AllLengths S] in
theorem unpack {I : Type} [Finite I] (a : I → y.ix)
    {U V} (v : Fans (rack a) U V)
    (s : S) {Z} (f : Mor Z (y.w s))
    (h : Shows (y := y.batch) (u := pack a) U s f) (i) : Shows (V i) s f := by
  obtain ⟨pos,mon,ran⟩ := h
  refine ⟨⟨fun j hj => component (pos.1 j hj) i, fun j hj => component (pos.2 j hj) i⟩,
    (bipro.monic_map_iff (fun j => _)).mp mon i, ?_⟩
  have e : Lines ((splitY a s).map y.real)
      (Rack.std (fun i => y.view (a i) (y.w s)))
      ((y.batch.atom (pack a)).run s).hom
      (fun i => ((y.atom (a i)).run s).hom) :=
    ⟨Atom.weigh_proj (fun i => y.atom (a i)) s, Atom.incl_weigh _ _⟩
  rw [← IsoA.pull_eq_push] at ran ⊢
  refine entry (e.pull (Rack.lines_std (fun i => (y.view (a i)).map f)).range)
    (W := fun i => y.real.sub (pad s (V i))) ?_ i
  erw [ran]
  exact (padY a s v).map y.real

variable {τ : Type} [Finite τ] {d : τ → ℕ} {p : Panel d}
  {m : Mosaic y p} {bgt : Budget} {P : Price y.cat}
  (cut : ∀ j, Sb (y.wire (m.tile j)))

public theorem show_all
    (good : (m.booth bgt P).Good) (w : (m.booth bgt P).screen.grid.Welcomes)
    (hy : y.batch.Good)
    {Z} {f : Mor Z (y.w (tUnit S))} (unit : ∀ j, Shows (cut j) (tUnit S) f)
    (s : S) : ∃ W, ∃ g : Mor W (y.w s), ∀ j, Shows (cut j) s g := by
  obtain ⟨_,g,mono,ran⟩ := expand_enclosure good w
    (encloses_tiles m bgt cut P hy _ f unit) s
  exact ⟨_, g, fun j => unpack _ (facets_fans m bgt cut (.atom j)) s g
    ⟨mono.source (.atom j), mono.monic (.atom j), ran (.atom j)⟩ ()⟩

public theorem earns
    {M ι : Type} {x : Hall S} {g : Game x y M ι} {t : ℝ}
    (tic : Ticket g.batch (m.booth bgt P) t) (charge : IsCharge g.ψ)
    (hy : y.batch.Good)
    {Z} {f : Mor Z (y.w (tUnit S))} (unit : ∀ j, Shows (cut j) (tUnit S) f)
    {v : ℝ} (value : g.ψ (y.cat.unpack Z) - g.ψ (y.cat.unpack (y.w (tUnit S))) = v)
    (s : S) : ∃ W, ∃ i : Mor W (y.w s), (∀ j, Shows (cut j) s i) ∧
      g.ψ (y.cat.unpack W) - g.ψ (y.cat.unpack (y.w s)) = len S s * v := by
  subst v
  have r := show_all cut tic.good tic.welcomes hy unit
  obtain ⟨_,_,h⟩ := r s
  exact ⟨_,_,h,show_reading tic charge hy cut r h unit⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Display
