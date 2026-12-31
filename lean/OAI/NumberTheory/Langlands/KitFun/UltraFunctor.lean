module

public import OAI.NumberTheory.Langlands.LabelUltra
public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.UFrame.Germ

/-!
# Ultraproduct of repetition functors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Lab Filter

noncomputable section

namespace KitFun

variable {I : Type} (F G : LabelFamily I)
variable (h : F.U = G.U) (g : ∀ i, KitFun (F.K i) (G.K i))
  (ok : ∀ A, F.ok A → G.ok (fun i => g i (A i)))

namespace Ultra

abbrev obj (A : Lab F.kit) : Lab G.kit where
  carrier := G.U.Germ (fun i => g i (A.seq i))
  str := ⟨fun i => g i (A.seq i), ok _ A.ok_seq, G.U.cls, G.U.cls_surjective, G.U.cls_eq⟩

/-- Coordinates need only be defined almost everywhere. -/
structure Coord where
  seq : (i : I) → Option (g i).Coord
  valid : ∀ᶠ i in G.U.f, ∃ t, seq i = some t

variable {F G g}

def Coord.get (c : Coord F G g) (i) {A : Lab (F.K i)} (x : g i A) : A :=
  match c.seq i with
  | some t => (g i).read t x
  | none => Classical.ofNonempty

def read (c : Coord F G g) {A : Lab F.kit} (x : obj F G g ok A) : A :=
  UFrame.Germ.lift (fun u => A.cls (fun i => c.get i (u i))) (by
    intro u v huv
    apply A.cls_eq_iff.mpr
    rw [h]
    exact huv.mono (fun i => congrArg (c.get i))) x

lemma read_ext {A : Lab F.kit} {x y : obj F G g ok A}
    (he : ∀ c, read h ok c x = read h ok c y) : x = y := by
  obtain ⟨x, rfl⟩ := (obj F G g ok A).surjective_cls x
  obtain ⟨y, rfl⟩ := (obj F G g ok A).surjective_cls y
  apply (obj F G g ok A).cls_eq_iff.mpr
  by_contra hxy
  have hbad : ∀ᶠ i in G.U.f, ∃ t : Option (g i).Coord,
      ∃ u, t = some u ∧ (g i).read u (x i) ≠ (g i).read u (y i) := by
    filter_upwards [(Ultrafilter.eventually_not.mpr hxy)] with i hi
    by_contra! he'
    exact hi ((g i).read_ext (fun u => he' _ _ rfl))
  obtain ⟨t, ht⟩ := G.U.eventually_exists.mp hbad
  let c : Coord F G g := ⟨t, ht.mono fun i h => ⟨_, h.choose_spec.1⟩⟩
  have he' : ∀ᶠ i in G.U.f, c.get i (x i) = c.get i (y i) := by
    rw [← h]
    exact A.cls_eq_iff.mp (he c)
  obtain ⟨i, hi, u, hu, hne⟩ := (he'.and ht).exists
  exact hne (by simpa only [Coord.get, c, hu] using hi)

def mapOf {A B : Lab F.kit} (v : ∀ i, Map (A.seq i) (B.seq i)) :
    Map (obj F G g ok A) (obj F G g ok B) where
  toFun := G.U.map (fun i => (g i).map (v i))
  isMap' := ⟨fun i => (g i).map (v i), fun _ => rfl⟩

theorem read_mapOf {A B : Lab F.kit} {f : A → B} (v : ∀ i, Map (A.seq i) (B.seq i))
    (hv : A.Reps B f (fun i => v i)) (c) (x) :
    read h ok c (mapOf ok v x) = f (read h ok c x) := by
  obtain ⟨x,rfl⟩ := (obj F G g ok A).surjective_cls x
  change B.cls (fun i => c.get i ((g i).map (v i) (x i))) = f (A.cls (fun i => c.get i (x i)))
  rw [hv, B.cls_eq_iff, h]
  filter_upwards [c.valid] with i hi
  obtain ⟨t, ht⟩ := hi
  simp only [Coord.get, ht, KitFun.read_map]

def pairOf (A B : Lab F.kit) :
    Map ((obj F G g ok A).prod (obj F G g ok B)) (obj F G g ok (A.prod B)) where
  toFun p := G.U.map₂ (fun i a b => (g i).pairMap _ _ (a,b)) p.1 p.2
  isMap' := ⟨fun i => (g i).pairMap _ _, fun _ => rfl⟩

theorem read_pairOf {A B : Lab F.kit} (c) (x) :
    read h ok c (pairOf ok A B x) = (read h ok c x.1, read h ok c x.2) := by
  obtain ⟨x, rfl⟩ := ((obj F G g ok A).prod (obj F G g ok B)).surjective_cls x
  change (A.prod B).cls (fun i => c.get i ((g i).pairMap _ _ (x i))) =
    (A.prod B).cls (fun i => (c.get i (x i).1, c.get i (x i).2))
  rw [(A.prod B).cls_eq_iff, h]
  filter_upwards [c.valid] with i hi
  obtain ⟨t, ht⟩ := hi
  simp only [Coord.get, ht, KitFun.read_pairMap]

end Ultra

/-- Ultraproduct of repetition functors, under a common ultrafilter. We
only need to check that the objects remain in budget. The output label
carrier is the conventional ultraproduct (`G.U.Germ`). -/
def ultra : KitFun F.kit G.kit where
  obj := Ultra.obj F G g ok
  map f := Ultra.mapOf ok (Classical.choose f.isMap)
  pairMap := Ultra.pairOf ok
  Coord := Ultra.Coord F G g
  read := fun c => Ultra.read h ok c
  read_map _ f := Ultra.read_mapOf h ok _ (Classical.choose_spec f.isMap) _
  read_pairMap := Ultra.read_pairOf h ok
  read_ext := Ultra.read_ext h ok

variable {F G g}
variable {A B : Lab F.kit}

local notation "P" => ultra F G h g ok

theorem ultra_map {f : Map A B} {v : ∀ i, Map (A.seq i) (B.seq i)}
    (hv : A.Reps B f (fun i => v i)) :
    (P A).Reps (P B) ((P).map f) (fun i => (g i).map (v i)) := by
  intro x
  change (P).map f ((P A).cls x) = Ultra.mapOf ok v ((P A).cls x)
  refine (P).read_ext fun c => ?_
  rw [(P).read_map]
  exact (Ultra.read_mapOf h ok v hv c ((P A).cls x)).symm

theorem ultra_mul (A B : Lab F.kit) :
    ((P A).prod (P B)).Reps (P (A.prod B)) ((P).mul A B) (fun i => (g i).mul _ _) :=
  fun _ => rfl

theorem ultra_gate_map {e : Gate A B} {v : ∀ i, Map (A.seq i) (B.seq i)}
    (hv : A.Reps B e (fun i => v i)) :
    (P A).Reps (P B) ((P).gate e) (fun i => (g i).map (v i)) :=
  ultra_map (f := e.toMap) h ok hv

theorem ultra_gate {e : Gate A B} {v : ∀ i, Gate (A.seq i) (B.seq i)}
    (hv : A.Reps B e (fun i => v i)) :
    (P A).Reps (P B) ((P).gate e) (fun i => (g i).gate (v i)) :=
  ultra_gate_map h ok (v := fun i => (v i).toMap) hv

end KitFun

end
end OAI.NumberTheory.Langlands
