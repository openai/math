module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.EchoChain

/-!
# From a pair of probe tests to a compatible comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Probe Pane CategoryTheory.Functor

lemma Booted.whisker {C D : Type} [Category.{0} C] [Category.{0} D] {F : C ⥤ D}
    {X Y Z T : ℕ ⥤ C} {a : X ⟶ Y} {b : Z ⟶ T} (h : Booted a b) (ff : F.FullyFaithful) :
    Booted (whiskerRight a F) (whiskerRight b F) :=
  h.map (ff.whiskeringRight _)

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}
variable {D A B V : DGCat.{0}} [Stable D] [Stable A] [Stable V]
variable {P : Price D.triCat} {Q : Price (Probe.cat ℚ d A).triCat}
variable {Ω : D.Obj ⥤ (Probe.cat ℚ d A).Obj}
variable {J : Enh A B}

/-- Secondary test on a joint probe. -/
structure Theater (s : Set (ι → ℚ)) (P : Price D.triCat)
    (Q : Price (Probe.cat ℚ d A).triCat) (J : Enh A B) (V : DGCat.{0}) [Stable V] where
  joint : D.Obj ⥤ (SubLine.cat d s V).Obj
  localPrice : (ι → ℚ) → Cuts V.triCat
  scene : Enh V B
  partner : D.Obj ⥤ (Probe.cat ℚ d A).Obj
  link : Nonempty
    (partner ⋙ view d s J ≅ joint ⋙ (scene.post (SubLine.shape d s)).h)
  partner_leg {X Y : D.Obj} {f : X ⟶ Y} {t} : Leg P.toCuts t f →
    Leg Q.toCuts t (partner.map f)
  leg {X Y : D.Obj} {f : X ⟶ Y} {t} : Leg P.toCuts t f → ∀ x : SubLine d s,
    Leg (localPrice x.level) t ((vert V x).h.map (joint.map f))
  mono {x y} : x ≤ y → ∀ {t X}, (localPrice x).Low t X → (localPrice y).Low t X

namespace Theater

variable (a : Theater s P Q J V) (r : ShowTimes s)

abbrev screen := (a.scene.post (SubLine.shape d s)).h

variable {Y Z : ℕ ⥤ D.Obj}
variable {K : ℕ ⥤ (Probe.cat ℚ d A).Obj}
variable {X T U H L : ℕ ⥤ (SubLine.cat d s B).Obj}

/-- A compatible early guess of the cut, using the secondary test. -/
def Opening (Y : ℕ ⥤ D.Obj) (b : T ⟶ U) : Prop :=
  ∃ (H : ℕ ⥤ (SubLine.cat d s V).Obj) (u : H ⟶ Y ⋙ a.joint),
    Echo b (whiskerRight u a.screen) ∧
    ∀ n (x : SubLine d s),
      Leg (a.localPrice (r.c n)) (r.θ n) ((vert V x).h.map (u.app n))

lemma opening {H L : ℕ ⥤ (SubLine.cat d s V).Obj} {b : T ⟶ U} {u : H ⟶ L}
    (l : ∀ n (x : SubLine d s),
      Leg (a.localPrice (r.c n)) (r.θ n) ((vert V x).h.map (u.app n)))
    (e : L ≅ Y ⋙ a.joint)
    (w : Echo b (whiskerRight u a.screen)) :
    a.Opening r Y b :=
  ⟨H,u ≫ e.hom, w.trans ((Echo.post _).symm.whisker _), fun n x =>
    (l n x).echo (((Echo.post e.hom).symm.app n).map _)⟩

variable {i : Z ⟶ Y}
variable (legs : ∀ n, Leg P.toCuts (r.θ n) (i.app n))
variable (test : P.Display Q Ω) (ff : (view d s J).FullyFaithful)

include legs test in
private lemma boot₁ :
    Booted (whiskerRight i a.partner) (whiskerRight i Ω) :=
  Leg.along (price := fun _ => Q.toCuts)
    (fun n => a.partner_leg (legs n)) (fun n => (legs n).display test)
    (fun n _ h => Q.high_mono h (r.anti (Nat.le_succ n)))

include legs test ff

private lemma boot :
    Booted (whiskerRight (whiskerRight i a.joint) a.screen)
      (whiskerRight (whiskerRight i Ω) (view d s J)) := by
  have h : Booted (whiskerRight (whiskerRight i a.partner) (view d s J))
      (whiskerRight (whiskerRight i Ω) (view d s J)) :=
    (boot₁ a r legs test).whisker ff
  exact h.echo_left ((Echo.two a.link.some i).trans (Echo.regroup ..).symm)

lemma compare (sun : SunLaw d s J)
    {k : K ⟶ Y ⋙ Ω}
    {β : X ⟶ K ⋙ view d s J} (sunny : ∀ n, Sunny (r.c n) (β.app n))
    {z : H ⟶ L} {b : T ⟶ U} (o : a.Opening r Y b)
    (ch : Chord z b (β ≫ whiskerRight k (view d s J))) :
    ∃ f : K ⟶ Z ⋙ Ω, f ≫ whiskerRight i Ω = k ∧ ∀ n,
      Echo (J.h.map ((Probe.eval ℚ d A (r.c n)).map (f.app n)))
        ((vert B (r.spot d n)).h.map (z.app n)) := by
  obtain ⟨H,u,e,l⟩ := o
  obtain ⟨x,cash,w,v⟩ := ch.echo (.refl _) e (.refl _)
  obtain ⟨ticket,g⟩ := a.boot r legs test ff cash
  let p : Film a.screen (view d s J) (whiskerRight i Ω) k :=
    ⟨H,_,_,u,whiskerRight i a.joint,cash,ticket,g,X,x,β,v⟩
  have plays : p.Plays r a.localPrice :=
    ⟨a.mono,l,fun n t => a.leg (legs n) t, sunny⟩
  obtain ⟨f,t,m⟩ := plays.matinee sun
  exact ⟨f,t,fun n => (m n).trans ((w.symm.app n).map _)⟩

end Theater

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
