module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Native
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-!
# Chart arcs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    (C : Scene S F)

def send (Q : Osc F) (i : R.I) : Tags.Hom (C.tags i) (C.overTags Q i) :=
  C.overTagsHom Q.incl i

def hear {Q : Osc F} (f : Osc.Hom Q F.osc) (i : R.I) :
    Tags.Hom (C.overTags Q i) (C.tags i) :=
  C.overTagsHom f i

variable {C} {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma tune_bears (v : C.Tune (F.perf A)) (i) (t) :
    ∃ g : C.Path A,
      (∀ s, g.strings s i = (v i).string.map (C.hear (F.eval s) i)) ∧
      g.Harbor 0 0 ∧ g.tune.Size 0 ∧ (g.evalTune t).Size 0 := by
  refine ⟨v.path,fun s => ?_,v.harbor_mer,v.size_mer,?_⟩
  · exact (v i).map_string _
  · change (v.mer.map (F.eval t)).Size 0
    rw [← Tune.mer_map]
    exact Tune.size_mer _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

open Gauge (Vic Congr)
open Wall Gale

variable {a} {z : S.Timbre p}

/-- The string function belongs to an admissible path through point `t`.
Doesn't include tier or label. -/
def Ride (X : Sheet p) (y : X.Pt → a.String z) (t : X.Pt) (b : ℝ) (k : ℕ) : Prop :=
  ∃ g : (a.scene z).Path X.A, (∀ s, g.strings s () = y s) ∧ g.Harbor b k ∧
    g.tune.Size b ∧ (g.evalTune t).Size 0

lemma Tests.ride {u : a.U z} {n r C} (h : Tests u n r C) {X y t b k}
    (g : Ride (a := a) (z := z) X y t b k) (hb : b ≤ r) (hk : k ≤ n)
    (hy : ∀ s, (y s).Bounded n) {d} (hd : d ∈ levels S n) :
    Majorant X (fun s => u d (y s)) t (C*b) := by
  obtain ⟨g,e,hg,hs,ht⟩ := g
  have eq : y = fun s => g.strings s () := (funext e).symm
  subst y
  exact h.arc d hd X g b hb (hg.mono le_rfl hk) hs hy t ht

abbrev over (a : l.Rig) (z : S.Timbre p) (Q : Osc l.field) : Tags a.profile Q.W Q.Frame :=
  (a.scene z).overTags Q ()

def send (a : l.Rig) (z) (Q : Osc l.field) : Tags.Hom (a.tags z) (a.over z Q) :=
  (a.scene z).send Q ()

def hear (a : l.Rig) (z) {Q} (f : Osc.Hom Q l.field.osc) :
    Tags.Hom (a.over z Q) (a.tags z) :=
  (a.scene z).hear f ()

abbrev Band (l : S.Scope p) (X : Sheet p) := l.field.perf X.A

abbrev voice (l : S.Scope p) (X : Sheet p) (s : X.Pt) :
    Osc.Hom (Band l X) l.field.osc := l.field.eval s

lemma ride_over (X : Sheet p) (x : (a.over z (Band l X)).Framed)
    {y : X.Pt → a.String z}
    (hy : ∀ s, x.string.map (a.hear z (voice l X s)) = y s) (t : X.Pt) :
    Ride X y t 0 0 := by
  let v : (a.scene z).Tune (Band l X) := fun _ => x
  obtain ⟨g,e,rest⟩ := Scene.tune_bears v () t
  exact ⟨g,fun s => (e s).trans (hy s),rest⟩

section osc

variable {Q Q' : Osc l.field}

lemma vic_map (f : Osc.Hom Q Q') {x y : S.MG Q.Frame} (h : Vic Q.depth x y) :
    Vic Q'.depth (Gauge.map f.frame x) (Gauge.map f.frame y) := by
  obtain ⟨t,ht,c⟩ := h
  exact ⟨_,ht,c.map _ (f.frame_depth _)⟩

def SoftAt (a : l.Rig) (Q : Osc l.field) (w : a.Key → Q.W) : Prop :=
  ∃ s > 0, ∀ k, w k ∈ Q.bracket s

lemma SoftAt.map {w} (h : a.SoftAt Q w) (f : Osc.Hom Q Q') : a.SoftAt Q' (f.w ∘ w) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s,hs,fun k => f.w_bracket s (h k)⟩

private lemma cm_over (a : l.Rig) (z N) (Q : Osc l.field) :
    ∃ B, (a.run N 0).Solves (a.over z Q) B ∧ Vic Q.depth (B false) 1 := by
  let f : Tags.Hom (a.tags z) (a.over z Q) := a.send z Q
  have g := (a.cm_plays z N).toSolves.map f
  rw [map_run,show f.base ∘ (0 : a.Key → WI p) = 0 from funext fun _ => map_zero _] at g
  refine ⟨_,g,?_⟩
  have c := vic_map Q.incl (a.cmEnd_vic z)
  rw [map_one] at c
  exact c

lemma SoftAt.plays {w} (h : a.SoftAt Q w) (z N) :
    ∃ x : (a.over z Q).Framed, ∀ f : Osc.Hom Q l.field.osc,
      x.string.map (a.hear z f) = a.seed z N (f.w ∘ w) := by
  obtain ⟨B₀,g₀,c₀⟩ := cm_over a z N Q
  obtain ⟨s,hs,h⟩ := h
  have al : Align Q.depth (fun _ => s)
      (a.run N w) (a.over z Q) (a.run N 0) (a.over z Q) :=
    Tagged.refl.align_run N (fun k => by rw [Pi.zero_apply,sub_zero,Q.comap_depth]; exact h k)
  have ok : (a.over z Q).DepthOK Q.depth p.val := (a.scene z).depthOK Q ()
  obtain ⟨B,g,e⟩ := al.solve ok (a.rhythm_const hs) g₀
  have c := Vic.trans Q.depth_anti ⟨s,hs,e false⟩ c₀
  refine ⟨g.frame,fun f => ?_⟩
  have pl := g.plays.map (a.hear z f)
  rw [map_run] at pl
  have c' := vic_map f c
  rw [map_one] at c'
  exact (IsSeed.seed_eq ⟨pl,c'⟩).symm

end osc

theorem SoftAt.ride {X : Sheet p} {w} (h : a.SoftAt (Band l X) w)
    (z N) (t : X.Pt) :
    Ride X (fun s => a.seed z N ((voice l X s).w ∘ w)) t 0 0 := by
  obtain ⟨x,hx⟩ := h.plays z N
  exact ride_over X x (fun s => hx _) t

theorem Tested.arpeggio {X : Sheet p} {w} (h : a.SoftAt (Band l X) w)
    {u : a.U z} {n C} (hu : Tested u n C) {d} (hd : d ∈ levels S n)
    (N) (t : X.Pt) :
    Majorant X (fun s => u d (a.seed z N ((voice l X s).w ∘ w))) t 0 := by
  obtain ⟨_,hr,test⟩ := hu
  rw [← mul_zero C]
  refine Tests.ride test (h.ride z N t) hr.le (Nat.zero_le _) (fun s => ?_) hd
  have g : a.Soft ((voice l X s).w ∘ w) := h.map (voice l X s)
  exact (g.bound z N).weaken (by simp)
