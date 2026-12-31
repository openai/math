module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Cabinet

/-!
# Extracting a predicted approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor

private lemma belt_hop {C D : DGCat.{0}} (F : Strict C D) (Y : (seq ⤇ C).Obj)
    {k} (m : Monotone k) :
    belt (hop m ((F.post seq).obj Y)) = belt (hop m Y) ⋙ F.h := by
  let i : belt (hop m ((F.post seq).obj Y)) ⟶ belt (hop m Y) ⋙ F.h :=
    NatTrans.ofSequence (fun _ => 𝟙 _) (fun n => by
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ F.h.map ((belt (hop m Y)).map (stride n))
      erw [Category.comp_id,Category.id_comp,belt_stride,belt_stride,hop_step,hop_step,F.post_go]; rfl)
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ y f => ?_)
  rw [← Category.assoc]
  refine (Category.comp_id _).symm.trans ((i.naturality f).trans ?_)
  exact (Category.comp_id _).symm

private lemma batch_map {C D : TriCat.{0}} {F : C ⥤ D} (e : TriCat.Exact F)
    {p q} (h : ∀ X, p X → Batch q (F.obj X)) : ∀ X, Batch p X → Batch q (F.obj X) := by
  intro X x
  induction x with
  | zero => exact Batch.zero.iso (e.isZero (Limits.isZero_zero _)).isoZero.symm
  | item x => exact h _ x
  | mid u _ _ a b => exact .mid (u.map e) a b


open Filter Stem

variable {I : Type} {U : UFrame I} {b c : Bay U}

open Functor Probe Pane

variable {ι : Type} {d : ι → ℕ} {m : ℤ} {r : Run ι m}
variable {S C : Type} [Category.{0} S] [Preadditive S] [Linear ℚ S]
variable [Category.{0} C] [Preadditive C] [Linear ℚ C]

variable [RoofLaw] [BUP.Law] [U.CI] {i : S ⥤ C} [i.Additive]
variable {D : DGCat.{0}}

variable {W : Type} [Category.{0} W] [Preadditive W] [Linear ℚ W]
variable (s : C ⥤ W) [s.Additive]
variable (j : (cpx W ⇉ D).Obj)
variable {p : Crop d r i} {Ω : (D ⇉ Probe.cat ℚ d c.sea).Obj}
variable {J : (D ⇉ Probe.cat ℚ (Sum.elim d d) c.sea).Obj}
variable [b.Coins] [c.Coins] [Fintype ι] [Stable D]
variable [PricingAPI] [SubLine.PatchAPI.{0}]
variable {P : Price D.triCat} {ζ : ι → ℂ} {ac : AxisCurry ℚ d d c.sea}
variable (k : Cabinet (b := b) p ((cpx.map s).h ⋙ j.h) Ω J)

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


include k

lemma Cabinet.harvest [RegionAPI] [StrictifyLaw] [RangeLaw.{0}] [SubLine.TipAPI.{0}]
    (e : ac.Broad) (bath : Bath P ζ Ω J ac r)
    (cells : (cpx W).Obj → Prop)
    (cell : ∀ n, r.Hot n → ∀ a, p.cell n a →
      cells ((cpx W).triCat.shift ((cpx.ι W).obj (s.obj a)) (-r.degree (n+1))))
    (t : S ⥤ W) [t.Additive] (same : i ⋙ s = t)
    (Y : (seq ⤇ cpx S).Obj)
    (Z : (seq ⤇ cpx W).Obj) (y : Z = ((cpx.map t).post seq).obj Y)
    {X} (dc : P.DirectComplete) (ticket : r.Ticket d P X)
    (x : P.StrongSeq X) (z : Nonempty (j.comp Z ≅ X)) :
    ∃ K, ∃ f : K ⟶ Z, (∀ n, Batch (C := (cpx W).triCat) cells (K.ob n)) ∧
      Predict P r.p ((j.post seq).h.map f) := by
  obtain ⟨K,v,h,a⟩ := k.heat ((Rig.strict _).comp (Rig.enh _)) e (belt (hop r.mono Y)) bath
  have eq : belt (hop r.mono Z) =
      (belt (hop r.mono Y) ⋙ (cpx.map i).h) ⋙ (cpx.map s).h := by
    subst t
    rw [y, belt_hop, cpx.map_comp, Strict.comp_h, Functor.assoc]
  obtain ⟨w,aw⟩ : ∃ w : K ⋙ (cpx.map s).h ⟶ belt (hop r.mono Z),
      Tram r P c.price Ω.h (whiskerRight w j.h) := by
    rw [eq]; exact ⟨whiskerRight v _,a⟩
  obtain ⟨f,g⟩ := exit_tram ticket dc bath.sound x z.some aw
  refine ⟨_,f,fun n => batch_map (cpx.map s).exact ?_ _ (h (r.last n)).1,g⟩
  rintro _ ⟨d,_,hot,a,u,rfl⟩
  refine Batch.iso (.item (cell _ hot a u)) ?_
  have w : (cpx.ι W).obj (s.obj a) = (cpx.map s).h.obj ((cpx.ι C).obj a) :=
    congrArg (fun F => F.obj a) (cpx.ι_map s).symm
  rw [w]
  exact Iso.symm (C := (cpx W).Obj) ((cpx.map s).exact.shift ..).some

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
