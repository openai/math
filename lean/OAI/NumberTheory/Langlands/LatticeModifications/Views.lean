module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.DyeLoom
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Working with actual window views

Views are well-defined up to rank error. Through specialization, prices
only drop. A plate upgrades this to arbitrary actor batteries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {G : Palet N C}
variable {X Y Z : N} {A : G.Cut X} {B : G.Cut Y} {D : G.Cut Z}

theorem Moves.after {f : Mor X Y} {g : Mor X Z} (hf : G.Moves A f B)
    (hg : G.Moves A g D) (e : IsoA Y Z) (eq : f ≫ₐ e.hom = g) :
    G.Moves B e.hom D :=
  ⟨e.hom_isIso, by rw [← hf.eq, ← map_seq, eq, hg.eq]⟩

theorem Moves.tensor_wr {f : Mor X Y} (hf : G.Moves A f B)
    {Z' : N} (e : IsoA Z Z') :
    G.Moves (G.wr A Z) (f ⊗ₐ e.hom) (G.wr B Z') := by
  rw [← wr_seq_wl]
  exact (hf.wr _).seq (G.wl_wr _ e.hom_isIso)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror
open scoped Ac
open Filter Topology

namespace Press

open CategoryTheory.Langlands

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {I : Type}
variable {D : Depot G} {F : TFun K N} {U : UFrame I} {A : I → Gear}
variable {J : (i : I) → TFun K (A i).N}
variable (M : Press D F U A J)


theorem knit_moves {X Y : M.p.loom.P.cat} (f : IsoA X Y) (s : M.p.loom.Fam X) :
    M.p.loom.H.c.Moves (M.p.loom.knit X s) (M.p.loom.e.map f.hom)
      (M.p.loom.knit Y (fun i => (A i).c.map (M.p.loom.co f.hom i) (s i))) :=
  ⟨M.p.loom.e.map_isIso f.hom_isIso, M.p.loom.map f.hom s⟩

theorem sp_moves {X Y : D.cat} (f : IsoA X Y) {s : D.g.Cut X} (hs : D.shop.sal s) :
    M.p.loom.H.c.Moves (M.p.d.sp s) (M.p.d.f.map f.hom) (M.p.d.sp (D.g.map f.hom s)) :=
  ⟨M.p.d.f.map_isIso f.hom_isIso, M.p.d.map_iso hs f.hom_isIso⟩

include M in
theorem rank (X : K) :
    Tendsto (fun i => (A i).c.rank (J i X)) U.f (𝓝 (G.rank (F X))) := by
  have t := M.p.loom.rank (M.p.b X)
  erw [← M.p.loom.H.c.isRank.iso (M.p.agree.app X), M.p.d.rank] at t
  exact t

theorem view_bot (X : K) : M.View X ⊥ (fun _ => ⊥) := by
  erw [View, Post.View, Loom.bot, Dye.bot, Palet.map_bot]

theorem view_top (X : K) : M.View X ⊤ (fun _ => ⊤) := by
  erw [View, Post.View, Loom.top, Dye.top, Palet.map_top]
  exact IsoA.hom_isIso _

variable {M}
variable {X Y : K} {s : G.Cut (F X)} {t : G.Cut (F Y)}
variable {s' : (i : I) → (A i).c.Cut (J i X)} {t' : (i : I) → (A i).c.Cut (J i Y)}

theorem View.moves (h : M.View X s s') :
    M.p.loom.H.c.Moves (M.p.d.sp s) (M.p.agree.app X).hom
      (M.p.loom.knit (M.p.b X) s') :=
  ⟨(M.p.agree.app X).hom_isIso, Eq.symm h⟩

theorem View.size (h : M.View X s s') (hs : D.sal s) :
    Tendsto (fun i => (A i).c.size (s' i) / (A i).c.W) U.f (𝓝 (G.size s / G.W)) := by
  have u := M.p.loom.size (M.p.b X) s'
  rw [h.moves.size, M.p.d.size hs] at u
  exact u

theorem View.congr (h : M.View X s s')
    {s'' : (i : I) → (A i).c.Cut (J i X)} (e : ∀ᶠ i in U.f, s' i = s'' i) :
    M.View X s s'' :=
  (M.p.loom.congr (M.p.b X) e).symm.trans h

theorem View.cost (h : M.View X s s') (k : M.View Y t t') (hs : D.sal s) (ht : D.sal t)
    (f : Mor X Y) :
    ∃ r ≤ G.cost s (F.map f) t / G.W,
      Tendsto (fun i => (A i).c.cost (s' i) ((J i).map f) (t' i) / (A i).c.W) U.f (𝓝 r) := by
  refine ⟨_, M.p.d.cost (M.script.write.map f) hs ht, ?_⟩
  erw [h.moves.cost k.moves (M.p.agree.natural f)]
  exact M.p.loom.cost (M.p.b.map f) s' t'

theorem View.map_iso (h : M.View X s s') (hs : D.sal s)
    {f : Mor X Y} (hf : f.IsIso) :
    M.View Y (G.map (F.map f) s) (fun i => (A i).c.map ((J i).map f) (s' i)) := by
  calc
    _ = M.p.loom.H.c.map (M.p.loom.e.map (M.p.b.map f))
        (M.p.loom.knit (M.p.b X) s') := (M.p.loom.map ..).symm
    _ = M.p.loom.H.c.map (M.p.agree.app Y).hom
        (M.p.loom.H.c.map (M.p.d.f.map (M.script.write.map f)) (M.p.d.sp s)) := by
      erw [← h.moves.eq, ← Palet.map_seq, ← Palet.map_seq]
      exact congrArg (fun g => M.p.loom.H.c.map g (M.p.d.sp s)) (M.p.agree.natural f).symm
    _ = _ := congrArg _ (M.p.d.map_iso hs (M.script.write.map_isIso hf))

theorem View.wr (h : M.View X s s') (hs : D.sal s) (Y : K) :
    M.View (X ⊗ₒ Y) (G.map (F.mul ..).hom (G.wr s (F Y)))
      (fun i => (A i).c.map ((J i).mul X Y).hom ((A i).c.wr (s' i) (J i Y))) := by
  have a := (M.p.d.moves_wr (X := M.script.write X) hs (M.script.write Y)).seq
    (M.sp_moves (M.script.write.mul X Y) (D.shop.wr hs _))
  have b := (h.moves.tensor_wr (M.p.agree.app Y)).seq
    ((M.p.loom.moves_wr (M.p.b X) s' (M.p.b Y)).seq (M.knit_moves (M.p.b.mul X Y) _))
  exact (a.after b (M.p.agree.app _) (M.p.agree.mul X Y)).eq.symm

variable {E : N} {V : ∀ i, (A i).N}

theorem View.plate_wr (h : M.View X s s') (hs : D.sal s) (T : M.Plate E V) :
    T.View X (G.wr s E) (fun i => (A i).c.wr (s' i) (V i)) := by
  have a := ((M.p.d.moves_wr (X := M.script.write X) hs (D.ink.of E)).inv.wr T.sp)
  have b := ((a.seq (M.p.loom.H.c.assoc_wr_wr ..)).seq (h.moves.tensor_wr T.iso)).seq
    (M.p.loom.moves_wr (M.p.b X) s' T.w)
  have eq := b.eq
  -- assoc
  erw [Mor.seq_assoc] at eq
  exact eq.symm

namespace Plate

variable {s : G.Cut (F X ⊗ₒ E)} {t : G.Cut (F Y ⊗ₒ E)}
variable {s' : ∀ i, (A i).c.Cut (J i X ⊗ₒ V i)} {t' : ∀ i, (A i).c.Cut (J i Y ⊗ₒ V i)}
variable (T : M.Plate E V)

include T in
theorem ranks :
    Tendsto (fun i => (A i).c.rank (V i)) U.f (𝓝 (G.rank E)) := by
  have r := M.p.loom.rank T.w
  erw [← M.p.loom.H.c.isRank.iso T.iso, M.p.loom.H.c.isRank.tensor, T.rank,
    mul_one, M.p.d.rank] at r
  exact r

theorem link_nat (f : Mor X Y) :
    M.p.d.f.map (M.script.write.map f ▷ₐ D.ink.of E) ▷ₐ T.sp ≫ₐ (T.link Y).hom =
      (T.link X).hom ≫ₐ M.p.loom.e.map (M.p.b.map f ▷ₐ T.w) := by
  simp only [link, IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom, Mor.seq_assoc]
  have nat : M.p.d.f.map (M.script.write.map f) ≫ₐ (M.p.agree.app Y).hom =
      (M.p.agree.app X).hom ≫ₐ M.p.loom.e.map (M.p.b.map f) := M.p.agree.natural f
  erw [← M.p.loom.e.mul_nat_right, ← raₐ% wr_seq,
    IsoA.inv_natural (M.p.d.f.mul_nat_right (M.script.write.map f) (D.ink.of E)),
    raₐ% wr_seq, raₐ% tAssoc_nat, tMap_aid, ← raₐ% tMap_seq, nat, Mor.aid_seq,
    ← raₐ% tMap_seq, Mor.seq_aid]

variable {T}

theorem View.moves (h : T.View X s s') :
    M.p.loom.H.c.Moves (M.p.loom.H.c.wr (M.p.d.sp s) T.sp) (T.link X).hom
      (M.p.loom.knit (M.p.b X ⊗ₒ T.w) s') :=
  ⟨(T.link X).hom_isIso, Eq.symm h⟩

theorem View.size (h : T.View X s s') (hs : D.sal s) :
    Tendsto (fun i => (A i).c.size (s' i) / (A i).c.W) U.f (𝓝 (G.size s / G.W)) := by
  have u := M.p.loom.size (M.p.b X ⊗ₒ T.w) s'
  rw [h.moves.size, Palet.size_wr, T.rank, mul_one, M.p.d.size hs] at u
  exact u

theorem View.cost (h : T.View X s s') (k : T.View Y t t') (hs : D.sal s) (ht : D.sal t)
    (f : Mor X Y) :
    ∃ r ≤ G.cost s (F.map f ▷ₐ E) t / G.W,
      Tendsto (fun i => (A i).c.cost (s' i) ((J i).map f ▷ₐ V i) (t' i) / (A i).c.W)
        U.f (𝓝 r) := by
  refine ⟨_, M.p.d.cost (M.script.write.map f ▷ₐ D.ink.of E) hs ht, ?_⟩
  have u := M.p.loom.cost (M.p.b.map f ▷ₐ T.w) s' t'
  erw [← h.moves.cost k.moves (T.link_nat f), Palet.cost_wr, T.rank, mul_one] at u
  exact u

end Plate

variable (M)

/-- When the spectator itself belongs to the ambient wire system. -/
def basePlate (Y : K) : M.Plate (F Y) (fun i => J i Y) where
  mem := M.p.bounded Y
  sp := tUnit _
  rank := M.p.loom.H.c.unit_rank
  iso := (tRUnit _).trans (M.p.agree.app Y)

theorem basePlate_view {u : G.Cut (F X ⊗ₒ F Y)}
    {u' : (i : I) → (A i).c.Cut (J i X ⊗ₒ J i Y)}
    (hu : D.sal u)
    (h : M.View (X ⊗ₒ Y) (G.map (F.mul X Y).hom u)
      (fun i => (A i).c.map ((J i).mul X Y).hom (u' i))) :
    (M.basePlate Y).View X u u' := by
  let a := M.p.d.f.mul (M.script.write X) (M.script.write Y)
  let f := M.p.d.f.map (M.script.write.mul X Y).hom
  let g := M.p.loom.e.mul (M.p.b X) (M.p.b Y)
  let w := M.p.b.mul X Y
  let j := M.p.loom.e.iso w
  let x := M.p.agree.app X
  let y := M.p.agree.app Y
  let z := M.p.agree.app (X ⊗ₒ Y)
  have eq : (a.hom ≫ₐ f) ≫ₐ z.hom = x.hom ⊗ₐ y.hom ≫ₐ g.hom ≫ₐ j.hom :=
    M.p.agree.mul X Y
  have nat : (tRUnit _).hom ≫ₐ f ≫ₐ z.hom ≫ₐ j.inv =
      ((M.basePlate Y).link X).hom := by
    change _ = (a.inv ▷ₐ _ ≫ₐ (tAssoc ..).hom) ≫ₐ
      x.hom ⊗ₐ ((tRUnit _).hom ≫ₐ y.hom) ≫ₐ g.hom
    have e : x.hom ⊗ₐ ((tRUnit _).hom ≫ₐ y.hom) =
        _ ◁ₐ (tRUnit _).hom ≫ₐ x.hom ⊗ₐ y.hom := by erw [← tMap_seq, Mor.aid_seq]
    erw [Mor.seq_assoc, e, Mor.seq_assoc, raₐ% tAssoc_tRUnit, raₐ% tRUnit_nat]
    have eq' := congrArg (fun m => a.inv ≫ₐ m ≫ₐ j.inv) eq
    simp only [Mor.seq_assoc, IsoA.inv_hom_seq, IsoA.hom_inv, Mor.seq_aid] at eq'
    exact congrArg _ eq'
  have k : M.p.loom.H.c.Moves (M.p.loom.knit (M.p.b X ⊗ₒ M.p.b Y) u') j.hom _ :=
    M.knit_moves w u'
  have t := (M.p.loom.H.c.runit _).seq
    ((M.sp_moves (M.script.write.mul X Y) hu).seq (h.moves.seq k.inv))
  erw [nat] at t
  exact t.eq.symm

/-- Any battery of rank one can be followed with exact rank one on components. -/
theorem plate (hA : ∀ i, (A i).On) (hE : G.rank E = 1) :
    ∃ (V : ∀ i, (A i).N), Nonempty (M.Plate E V) ∧ ∀ i, (A i).c.rank (V i) = 1 := by
  classical
  obtain ⟨X,⟨e⟩⟩ := M.p.battery (D.ink.of E)
  let r (i) := (A i).c.rank (X.val i)
  have hr : Tendsto r U.f (𝓝 1) := by
    have t := M.p.loom.rank X
    erw [← M.p.loom.H.c.isRank.iso e, M.p.d.rank, hE] at t
    exact t
  have hp : ∀ᶠ i in U.f, 0 < r i := hr.eventually (lt_mem_nhds zero_lt_one)
  choose H hH using (show ∀ i, ∃ H : (A i).N, 0 < r i → (A i).c.rank H = (r i)⁻¹ from by
    intro i
    by_cases h : 0 < r i
    · obtain ⟨H,e⟩ := (hA i).ranks _ (inv_pos.mpr h)
      exact ⟨H, fun _ => e⟩
    · exact ⟨0, fun h' => (h h').elim⟩)
  have hlim : Tendsto (fun i => (A i).c.rank (H i)) U.f (𝓝 1) := by
    have inv := hr.inv₀ one_ne_zero
    rw [inv_one] at inv
    exact inv.congr' (hp.mono fun i h => (hH i h).symm)
  let Z := Ac.piObj H
  have bz := M.p.loom.mem Z (by
    exact ⟨2, hlim.eventually (ge_mem_nhds one_lt_two)⟩)
  let T : M.p.loom.P.cat := ⟨Z,bz⟩
  let V (i) := if 0 < r i then X.val i ⊗ₒ H i else tUnit (A i).N
  have hv (i) : (A i).c.rank (V i) = 1 := by
    unfold V
    split
    · rename_i h
      rw [(A i).c.isRank.tensor, hH i h]
      exact mul_inv_cancel₀ h.ne'
    · exact (A i).c.unit_rank
  have bv := M.p.loom.mem (Ac.piObj V) ⟨1, .of_forall (fun i => (hv i).le)⟩
  have tail : ∀ᶠ i in U.f, Nonempty (IsoA (X.val i ⊗ₒ H i) (V i)) := by
    filter_upwards [hp] with i hi
    rw [show V i = _ from ite_eq_left hi]
    exact ⟨.refl _⟩
  obtain ⟨j⟩ := M.p.loom.tail (X := X ⊗ₒ T) (Y := ⟨_,bv⟩) tail
  exact ⟨V, ⟨⟨bv, M.p.loom.e T, tendsto_nhds_unique (M.p.loom.rank T) hlim,
    (e.tensor (.refl _)).trans ((M.p.loom.e.mul X T).trans j)⟩⟩, hv⟩

end Press
end OAI.NumberTheory.Langlands.LatticeModifications.Mirror
