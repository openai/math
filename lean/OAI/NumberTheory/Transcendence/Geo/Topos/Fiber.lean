module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near

/-!
# Fiber of a map of complexes of sheaves

Uses `Cx.fiber` on stalks, with product sheet structure. Its complex
of sections identifies with the fiber of the map on sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {A' : CxSh S} {B' : CxSh S}
variable {i : ℤ}

@[implicit_reducible]
def fiber (u : A.Hom B) : CxSh S where
  stalk p := Cx.fiber (u.app p)
  sheets i := (A.sheets i).prod (B.sheets (i-1))
  additive i := inferInstanceAs (((A.sheets i).prod (B.sheets _)).Additive)
  d_map {i j} h _ _ hs := ⟨A.d_map h hs.1,
    (B.map_reindex (show i = j-1 by omega) (u.map i hs.1)).sub
      (B.d_map (by omega) hs.2)⟩

variable {u : A.Hom B} {u' : A'.Hom B'}

theorem IsGE.fiber {b c} (ha : A.IsGE b) (hb : B.IsGE c) :
    (fiber u).IsGE (min b (c+1)) :=
  fun p => Cx.fiber.isGE (ha p) (hb p)

theorem BoundedBelow.fiber (ha : A.BoundedBelow) (hb : B.BoundedBelow) :
    (fiber u).BoundedBelow := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact (ha.fiber hb).boundedBelow

namespace fiber

def π (u : A.Hom B) : (fiber u).Hom A where
  app p := Cx.fiber.π (u.app p)
  map _ := Sheets.map_fst _ _

theorem sq_stalk {a : A.Hom A'} {b : B.Hom B'} (h : u'.comp a = b.comp u) (p : S.pt) :
    (u'.app p).comp (a.app p) = (b.app p).comp (u.app p) :=
  congrArg (fun f => f.app p) h

def map (a : A.Hom A') (b : B.Hom B') (h : u'.comp a = b.comp u) :
    (fiber u).Hom (fiber u') where
  app p := Cx.fiber.map _ _ (sq_stalk h p)
  map _ _ _ hs := ⟨a.map _ hs.1, b.map _ hs.2⟩

theorem sq_section {a : A.Hom A'} {b : B.Hom B'} (h : u'.comp a = b.comp u) (U : Sh S) :
    (u'.onSection U).comp (a.onSection U) = (b.onSection U).comp (u.onSection U) :=
  congrArg (fun f => f.onSection U) h

/-- Identification on sections. -/
def pack (u : A.Hom B) (U : Sh S) :
    Cx.fiber (u.onSection U) ⟶ₖ (fiber u).sectionCx U :=
  (fiber u).toSection U
    (fun p x => Cx.fiber.map (A.sectionEval U p x) (B.sectionEval U p x) rfl)
    (fun _ s => (Cx.fiber.fst s).map.pair (Cx.fiber.snd s).map)

def unpack {U : Sh S} (s : ((fiber u).sectionCx U).E i) :
    (Cx.fiber (u.onSection U)).E i :=
  Cx.fiber.mk ⟨_, (Sheets.map_fst _ _).comp s.map⟩ ⟨_, (Sheets.map_snd _ _).comp s.map⟩

theorem bijective_pack (u : A.Hom B) (U : Sh S) (i) :
    Function.Bijective ((pack u U).f i) :=
  ⟨fun _ _ h => congrArg unpack h, fun s => ⟨unpack s, rfl⟩⟩

theorem qiso_pack (u : A.Hom B) (U : Sh S) : (pack u U).Qiso :=
  Cx.Hom.qiso_of_bijective _ (bijective_pack u U)

theorem map_pack (a : A.Hom A') (b : B.Hom B') (h : u'.comp a = b.comp u) (U : Sh S) :
    ((map a b h).onSection U).comp (pack u U) =
      (pack u' U).comp (Cx.fiber.map _ _ (sq_section h U)) := rfl

theorem acyclic_section_iff {U : Sh S} :
    ((fiber u).sectionCx U).Acyclic ↔ (u.onSection U).Qiso := by
  rw [← Cx.fiber.acyclic_iff]
  refine forall_congr' fun i => ?_
  exact (Equiv.ofBijective _ (qiso_pack u U i)).subsingleton_congr.symm

theorem qiso_map_section_iff (a : A.Hom A') (b : B.Hom B')
    (h : u'.comp a = b.comp u) (U : Sh S) :
    ((map a b h).onSection U).Qiso ↔
      (Cx.fiber.map _ _ (sq_section h U)).Qiso :=
  ⟨fun hm => (qiso_pack u' U).cancel_left (by rw [← map_pack]; exact hm.comp (qiso_pack u U)),
    fun hm => (qiso_pack u U).cancel_right (by rw [map_pack]; exact (qiso_pack u' U).comp hm)⟩

end fiber

end OAI.NumberTheory.Transcendence.CxSh
