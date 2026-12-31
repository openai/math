module

public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.Concerto
public import OAI.NumberTheory.Langlands.WireSys.Over
import OAI.NumberTheory.Langlands.PackOn.Warp
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Plain
public import OAI.NumberTheory.Langlands.RawPP.Free
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Re-index the auxiliary colored slots

Use a color for every battery. An invertible change of wires respecting
rank will carry a slot to the slot colored by its image wire.
Relying on slot transport (singleton freeness), this is strictly
functorial after amplification. Routes still commute.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open Slots WireSys Amplifier

variable {κ : Type}

private def dye (e : Equiv.Perm κ) : Equiv.Perm (Slot κ) :=
  e.prodCongr (Equiv.refl ℕ)

private def shift (e : Equiv.Perm κ) (m : Move κ) : Move κ where
  toFun := dye e ∘ m ∘ (dye e).symm
  injective := (dye e).injective.comp (m.injective.comp (dye e).symm.injective)
  color x := (congrArg e (m.color ((dye e).symm x))).trans (e.apply_symm_apply x.1)

private theorem shift_dye (e : Equiv.Perm κ) (m : Move κ) (x) :
    shift e m (dye e x) = dye e (m x) :=
  congrArg (dye e ∘ m) ((dye e).symm_apply_apply x)


private theorem shift_ext (e : Equiv.Perm κ) {m n : Move κ}
    (h : ∀ x, m (dye e x) = n (dye e x)) : m = n := by
  apply Move.ext
  rintro x
  obtain ⟨x,rfl⟩ := (dye e).surjective x
  exact h x

private def reslot (e : Equiv.Perm κ) : (store κ).Hom (store κ) where
  region r := dye e '' r
  move := shift e
  bot := Set.image_empty _
  inf _ _ := Set.image_inter (dye e).injective
  sup _ _ := Set.image_union ..
  tiny h := Set.Finite.image _ h
  one := shift_ext e fun x => shift_dye e 1 x
  mul m n := shift_ext e fun x => by
    change _ = shift e m (shift e n _)
    rw [shift_dye,shift_dye,shift_dye]
    rfl
  act m r := by
    change dye e '' ((show Move κ from m) '' r) = shift e m '' (dye e '' r)
    rw [Set.image_image, Set.image_image]
    exact congrArg (fun f => f '' r) (funext fun x => (shift_dye ..).symm)
  agree h := by
    apply (agree_iff ..).mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [shift_dye, shift_dye, (agree_iff ..).mp h hx]

private theorem reslot_serial (e : Equiv.Perm κ) (f) :
    (reslot e).move (Move.serial f) = Move.serial f :=
  shift_ext e fun _ => shift_dye ..


private theorem rho_ext {ρ τ : (store κ).Hom (store κ)}
    (a : ρ.region = τ.region) (b : ρ.move = τ.move) : ρ = τ := by
  cases ρ; cases τ; congr

private theorem reslot_id : reslot (Equiv.refl κ) = .id _ :=
  rho_ext (funext fun _ => Set.image_id _) (funext fun _ => Move.ext fun _ => rfl)

private theorem reslot_seq (e d : Equiv.Perm κ) :
    (reslot e).seq (reslot d) = reslot (e.trans d) :=
  rho_ext (funext fun r => Set.image_image (dye d) (dye e) r)
    (funext fun _ => Move.ext fun _ => rfl)

private theorem reslot_one (e : Equiv.Perm κ)
    {ρ : (store κ).Hom (store κ)} (he : ρ = reslot e)
    (p : (book κ).Morphism (book κ) ρ) (a : κ) :
    p (single (a,0)) = single (e a, 0) := by
  subst ρ
  apply Finset.coe_injective
  change (book κ).loc _ = _
  rw [p.loc]
  change dye e '' (↑({(a,0)} : Finset _) : Set (Slot κ)) =
    (↑({(e a,0)} : Finset _) : Set (Slot κ))
  rw [Finset.coe_singleton, Finset.coe_singleton, Set.image_singleton]; rfl

variable {C : Ac.{0}} [Tensor C] (P : WireSys C)

public abbrev Color := {X : C // P.mass X = 1}

variable {P} {K : PackOn (book (Color P)) C}

/-- Chosen battery identification at slot zero of each color. -/
public abbrev Wheel (K : PackOn (book (Color P)) C) :=
  ∀ a, IsoA (K.bat (single (a,0))) a.1


namespace Wheel
variable (w : Wheel K)

private inductive Marked : ∀ {i X}, IsoA (K.bat i) X → Prop
  | color (a) : Marked (w a)

private theorem mark_exists {i X} (a : Color P) (hi : i = single (a,0)) (hx : X = a.1) :
    ∃ u : IsoA (K.bat i) X, Marked w u := by
  subst i X
  exact ⟨_, .color a⟩

private theorem mark_uniq {i X} {u v : IsoA (K.bat i) X}
    (h : Marked w u) (h' : Marked w v) : u = v := by
  apply eq_of_heq
  suffices ∀ {i X j Y} {u : IsoA (K.bat i) X} {v : IsoA (K.bat j) Y},
      Marked w u → Marked w v → X = Y → u ≍ v from this h h' rfl
  rintro _ _ _ _ _ _ ⟨a⟩ ⟨b⟩ e
  obtain rfl : a = b := Subtype.ext e
  rfl


variable {T : WireSys C} (A : P.Amplifier K T) {F G : TFun C C}

/-- Strict layer: carries singleton battery identifications, in addition to being
induced by coherent transport. Kept opaque externally. -/
public def Strict (f : T.EmbOver F T) : Prop :=
  ∃ (e : Equiv.Perm (Color P))
    (ρ : (store (Color P)).Hom (store (Color P)))
    (p : (book (Color P)).Morphism (book (Color P)) ρ)
    (c : K.Transport K p F)
    (g : P.EmbOver F P),
  (∀ a, (e a).1 = F a.1) ∧
  ρ = reslot e ∧
  (∀ ⦃i X⦄ {u : IsoA (K.bat i) X}, Marked w u →
    Marked w ((c.bat i).trans (F.iso u))) ∧
  (∀ i {X} (r : P.pred (K.bat i ⊗ₒ X)),
    f (A.close i r) = A.close (p i) (P.map (adapter c i X).inv (g r)))


public theorem rise_exists [Reamp.{0}] (full : A.Full)
    (e : Equiv.Perm (Color P)) (he : ∀ a, (e a).1 = F a.1)
    (g : P.EmbOver F P) : ∃ f : T.EmbOver F T, Strict w A f := by
  let p := Classical.ofNonempty (α := (book _).Morphism (book _) (reslot e))
  choose u hu using fun a => mark_exists w (e a) (reslot_one e rfl p a) (he a).symm
  obtain ⟨c,hc⟩ := K.warp K p F fun a => (u a).trans (F.iso (w a)).symm
  refine ⟨(full.liftEmb (A.pull c) g.toEmb).asOver, e, reslot e, p,c,g,he,rfl,?_,?_⟩
  · rintro i X v h
    cases h with
    | color a =>
        rw [hc, IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.trans_refl]
        exact hu _
  · intro i X r
    exact (liftEmb_close full _ g.toEmb i r).trans ((A.pull_spec c).close i _)

variable {w A}
public theorem Strict.uniq {f g : T.EmbOver F T} (h : Strict w A f) (k : Strict w A g)
    (free : P.Free) (full : A.Full) : f = g := by
  obtain ⟨e,_,p,c,x,he,rfl,h,hf⟩ := h
  obtain ⟨d,_,q,b,y,hd,rfl,k,hg⟩ := k
  obtain rfl : e = d := Equiv.ext fun a => Subtype.ext ((he a).trans (hd a).symm)
  have hp : p.chart = q.chart :=
    funext fun i => Finset.coe_injective ((p.loc i).trans (q.loc i).symm)
  obtain rfl : p = q := by cases p; cases q; congr

  obtain rfl : c = b := by
    refine PackOn.Transport.slot_ext fun a => IsoA.ext ?_
    apply (F.iso (w a)).hom_isIso.cancel_right.mp
    exact congrArg IsoA.hom (mark_uniq w (h (.color a)) (k (.color a)))
  obtain rfl : x = y :=
    congrArg Emb.asOver (free_ext free x.toEmb y.toEmb)
  ext X u
  obtain ⟨i,u,rfl⟩ := full u
  exact (hf ..).trans (hg ..).symm

public theorem strict_id (w : Wheel K) (A : P.Amplifier K T) :
    Strict w A (Emb.id _).embOverId := by
  refine ⟨.refl _, .id _, .id _, .id _, (Emb.id _).embOverId, fun _ => rfl,
    reslot_id.symm, ?_, ?_⟩
  · intro i X u h
    change Marked w ((IsoA.refl _).trans u)
    rw [IsoA.refl_trans]; exact h
  · intro i X r
    change A.close i r = A.close i (P.map (aid _ ≫ₐ aid _ ⊗ₐ aid _) r)
    rw [tMap_aid, Mor.aid_seq, PP.map_aid]


public theorem Strict.seq {f : T.EmbOver F T} {g : T.EmbOver G T}
    (h : Strict w A f) (k : Strict w A g) : Strict w A (f.seq g) := by
  obtain ⟨e,_,p,c,x,he,rfl,h,hf⟩ := h
  obtain ⟨d,_,q,b,y,hd,rfl,k,hg⟩ := k
  refine ⟨e.trans d,_,p.seq q,c.seq b,x.seq y,
    fun a => (hd _).trans (congrArg G (he a)), reslot_seq e d, ?_,?_⟩
  · intro i X u m
    have l := k (h m)
    refine (congrArg (Marked w) ?_).mpr l
    apply IsoA.ext
    change ((b.bat (p i)).hom ≫ₐ G.map (c.bat i).hom) ≫ₐ G.map (F.map u.hom) =
      (b.bat (p i)).hom ≫ₐ G.map ((c.bat i).hom ≫ₐ F.map u.hom)
    rw [G.map_seq,Mor.seq_assoc]
  · intro i X r
    rw [EmbOver.seq_app, hf, hg, y.app_map, ← P.toPP.map_seq]
    have a : G.map (adapter c i X).inv ≫ₐ (adapter b (p i) (F X)).inv =
        (adapter (c.seq b) i X).inv := by
      change G.map ((F.mul ..).inv ≫ₐ (c.bat i).inv ▷ₐ _) ≫ₐ
        (G.mul ..).inv ≫ₐ (b.bat (p i)).inv ▷ₐ _ =
        (G.map (F.mul ..).inv ≫ₐ (G.mul ..).inv) ≫ₐ
          (G.map (c.bat i).inv ≫ₐ (b.bat (p i)).inv) ▷ₐ _
      rw [raₐ% G.map_seq,raₐ% G.mul_inv_nat,G.map_aid,wr_seq,Mor.seq_assoc]
    rw [a]; rfl


public theorem Strict.spin {f : T.EmbOver F T} (h : Strict w A f) :
    ∃ (x : P.EmbOver F P), ∀ i, ∃ j, ∃ (a : IsoA (K.bat j) (F (K.bat i))),
      ∀ {X} (r : P.pred (K.bat i ⊗ₒ X)), f (A.close i r) =
        A.close j (P.map (((tRight _).iso a).trans (F.mul ..)).inv (x r)) := by
  obtain ⟨_,_,p,c,x,_,_,_,h⟩ := h
  exact ⟨x, fun _ => ⟨_,_,h _⟩⟩

/-- Permuted cut given at serial number zero is still at serial number zero. -/
public theorem Strict.at_slot {f : T.EmbOver F T} (h : Strict w A f) (a : Color P) :
    ∃ b, ∀ {X} (r : P.pred (K.bat (single (a,0)) ⊗ₒ X)),
      ∃ u, f (A.close _ r) = A.close (single (b,0)) u := by
  obtain ⟨e,_,p,_,_,_,l,_,h⟩ := h
  refine ⟨e a, fun r => ?_⟩
  rw [← reslot_one _ l p a]
  exact ⟨_, h _ r⟩


public theorem Strict.serial [Reamp.{0}]
    {s : ∀ X, Storage (store (Color P)) (T.pred X)}
    {f : T.EmbOver F T} (h : Strict w A f)
    (full : A.Full) (d : A.Dances (.id _) s)
    (n) {X} (r : T.pred X) :
    f ((s X).move (Move.serial n) r) = (s (F X)).move (Move.serial n) (f r) := by
  obtain ⟨e,_,p,c,x,_,rfl,_,h⟩ := h
  have hf i {Y} (u : P.pred (K.bat i ⊗ₒ Y)) :
      f (A.close i u) = (A.pull c).close i (x.toEmb u) :=
    (h i u).trans ((A.pull_spec c).close _ _).symm
  obtain ⟨i,u,rfl⟩ := full r
  obtain ⟨j,hj⟩ := (book _).exists_sends (Move.serial n) i
  have move :=
    ((A.pull_spec c).dances d).equiv hj (x.toEmb u)
  change (s (F X)).move ((reslot e).move (Move.serial n))
    ((A.pull c).close i (x.toEmb u)) = _ at move
  rw [reslot_serial] at move
  rw [show (s X).move (Move.serial n) _ = _ from d.equiv hj u, hf, hf, move]
  rw [PackOn.relocate, x.toEmb.app_map]; rfl

end Wheel
end OAI.NumberTheory.Langlands.LatticeModifications.Pins
