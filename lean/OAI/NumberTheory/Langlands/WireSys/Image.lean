module

public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPImage

/-!
# Images and preimages of subsystems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}

/-- Change the definitional content of membership. -/
def Sub.copy (U : S.Sub) (mem : ∀ {X}, S.pred X → Prop)
    (h : ∀ {X} (p : S.pred X), mem p ↔ U.mem p) : S.Sub where
  mem := mem
  top := (h _).mpr U.top
  bot := (h _).mpr U.bot
  inf hp hq := (h _).mpr (U.inf ((h _).mp hp) ((h _).mp hq))
  sup hp hq := (h _).mpr (U.sup ((h _).mp hp) ((h _).mp hq))
  map f _ hp := (h _).mpr (U.map f ((h _).mp hp))
  pre f _ hp := (h _).mpr (U.pre f ((h _).mp hp))
  cyl Y _ _ hp := (h _).mpr (U.cyl Y ((h _).mp hp))

namespace Emb

/-- Preimage of a subsystem. -/
def comap (f : S.Emb T) (V : T.Sub) : S.Sub where
  toClosed := f.toHom.comap V.toClosed
  cyl Y _ p hp := by
    change V.mem (f _)
    rw [app_cyl]
    exact V.cyl Y hp

@[simp] theorem mem_comap {f : S.Emb T} {V : T.Sub} {p : S.pred X} :
    (f.comap V).mem p ↔ V.mem (f p) := Iff.rfl

/-- Image of a subsystem. -/
def image (f : S.Emb T) (U : S.Sub) : T.Sub where
  toClosed := f.toHom.image U.toClosed
  cyl := by
    rintro Y _ _ ⟨_, hp, rfl⟩
    exact ⟨_, U.cyl Y hp, f.app_cyl ..⟩

theorem mem_image {f : S.Emb T} {U : S.Sub} {q : T.pred X} :
    (f.image U).mem q ↔ ∃ p, U.mem p ∧ f p = q := Iff.rfl

theorem image_mem (f : S.Emb T) {U : S.Sub} {p : S.pred X} (hp : U.mem p) :
    (f.image U).mem (f p) :=
  ⟨p, hp, rfl⟩

@[simp] theorem app_mem_image {f : S.Emb T} {U : S.Sub} {p : S.pred X} :
    (f.image U).mem (f p) ↔ U.mem p := by
  simp [mem_image]

theorem image_le_iff {f : S.Emb T} {U : S.Sub} {V : T.Sub} :
    f.image U ≤ V ↔ U ≤ f.comap V :=
  RawPP.Hom.image_le_iff (f := f.toHom) (U := U.toClosed) (V := V.toClosed)

@[simp] theorem comap_image (f : S.Emb T) (U : S.Sub) :
    f.comap (f.image U) = U := by
  ext; simp only [mem_comap, app_mem_image]

/-- Range subsystem. -/
def range (f : S.Emb T) : T.Sub where
  toClosed := f.toHom.range
  cyl := by
    rintro _ _ _ ⟨_, rfl⟩
    exact ⟨_, f.app_cyl ..⟩

theorem mem_range {f : S.Emb T} {q : T.pred X} :
    f.range.mem q ↔ ∃ p, f p = q := Iff.rfl

@[simp] theorem app_mem_range (f : S.Emb T) (p : S.pred X) : f.range.mem (f p) :=
  ⟨_, rfl⟩

@[simp] theorem image_top (f : S.Emb T) : f.image ⊤ = f.range := by
  ext
  simp only [mem_image, Sub.mem_top, true_and, mem_range]

theorem range_le_iff {f : S.Emb T} {V : T.Sub} :
    f.range ≤ V ↔ ∀ {X} (p : S.pred X), V.mem (f p) := by
  constructor
  · exact fun h _ p => h (app_mem_range f p)
  · rintro h _ _ ⟨p, rfl⟩
    exact h p

@[simp] theorem range_incl (U : S.Sub) : U.incl.range = U := by
  refine le_antisymm (range_le_iff.mpr (fun p => U.incl_mem p)) ?_
  exact fun _ _ hp => ⟨⟨_, hp⟩, rfl⟩

/-- Subsystem where two embeddings agree. -/
def eqLocus (f g : S.Emb T) : S.Sub where
  toClosed := f.toHom.eqLocus g.toHom
  cyl Y _ p hp := by
    change f p = g p at hp
    change f _ = g _
    rw [app_cyl, app_cyl, hp]

@[simp] theorem mem_eqLocus {f g : S.Emb T} {p : S.pred X} :
    (f.eqLocus g).mem p ↔ f p = g p := Iff.rfl

end Emb
end OAI.NumberTheory.Langlands.WireSys
