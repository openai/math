module

public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic

/-!
# Images and preimages of predicate subsystems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

variable {C : Ac} {S T : RawPP C} {X : C}

/-- Preimage of a subsystem. -/
def comap (f : S.Hom T) (V : T.Closed) : S.Closed where
  mem p := V.mem (f p)
  top {_} := by rw [app_top]; exact V.top
  bot {_} := by rw [app_bot]; exact V.bot
  inf hp hq := by rw [app_inf]; exact V.inf hp hq
  sup hp hq := by rw [app_sup]; exact V.sup hp hq
  map g _ hp := by rw [app_map]; exact V.map g hp
  pre g _ hp := by rw [app_pre]; exact V.pre g hp

@[simp] theorem mem_comap {f : S.Hom T} {V : T.Closed} {p : S.pred X} :
    (f.comap V).mem p ↔ V.mem (f p) := Iff.rfl

/-- Image of a subsystem. -/
def image (f : S.Hom T) (U : S.Closed) : T.Closed where
  mem q := ∃ p, U.mem p ∧ f p = q
  top := ⟨_, U.top, f.app_top⟩
  bot := ⟨_, U.bot, f.app_bot⟩
  inf := by
    rintro _ _ _ ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩
    exact ⟨_, U.inf hp hq, f.app_inf ..⟩
  sup := by
    rintro _ _ _ ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩
    exact ⟨_, U.sup hp hq, f.app_sup ..⟩
  map := by
    rintro _ _ g _ ⟨_, hp, rfl⟩
    exact ⟨_, U.map g hp, f.app_map ..⟩
  pre := by
    rintro _ _ g _ ⟨_, hp, rfl⟩
    exact ⟨_, U.pre g hp, f.app_pre ..⟩

theorem mem_image {f : S.Hom T} {U : S.Closed} {q : T.pred X} :
    (f.image U).mem q ↔ ∃ p, U.mem p ∧ f p = q := Iff.rfl

theorem image_mem (f : S.Hom T) {U : S.Closed} {p : S.pred X} (hp : U.mem p) :
    (f.image U).mem (f p) :=
  ⟨p, hp, rfl⟩

theorem image_le_iff {f : S.Hom T} {U : S.Closed} {V : T.Closed} :
    f.image U ≤ V ↔ U ≤ f.comap V := by
  constructor
  · exact fun h _ _ hp => h (f.image_mem hp)
  · rintro h _ _ ⟨_, hp, rfl⟩
    exact h hp

/-- Range subsystem. -/
def range (f : S.Hom T) : T.Closed where
  mem q := ∃ p, f p = q
  top := ⟨_, f.app_top⟩
  bot := ⟨_, f.app_bot⟩
  inf := by
    rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨_, f.app_inf ..⟩
  sup := by
    rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨_, f.app_sup ..⟩
  map := by
    rintro _ _ _ _ ⟨_, rfl⟩
    exact ⟨_, f.app_map ..⟩
  pre := by
    rintro _ _ _ _ ⟨_, rfl⟩
    exact ⟨_, f.app_pre ..⟩

theorem mem_range {f : S.Hom T} {q : T.pred X} :
    f.range.mem q ↔ ∃ p, f p = q := Iff.rfl

@[simp] theorem app_mem_range (f : S.Hom T) (p : S.pred X) : f.range.mem (f p) :=
  mem_range.mpr ⟨_, rfl⟩

@[simp] theorem image_top (f : S.Hom T) : f.image ⊤ = f.range := by
  ext
  simp only [mem_image, Closed.mem_top, true_and, mem_range]

/-- Subsystem where two homomorphisms agree. -/
def eqLocus (f g : S.Hom T) : S.Closed where
  mem p := f p = g p
  top {_} := by rw [app_top, app_top]
  bot {_} := by rw [app_bot, app_bot]
  inf hp hq := by rw [app_inf, app_inf, hp, hq]
  sup hp hq := by rw [app_sup, app_sup, hp, hq]
  map _ _ hp := by rw [app_map, app_map, hp]
  pre _ _ hp := by rw [app_pre, app_pre, hp]

@[simp] theorem mem_eqLocus {f g : S.Hom T} {p : S.pred X} :
    (f.eqLocus g).mem p ↔ f p = g p := Iff.rfl

end OAI.NumberTheory.Langlands.RawPP.Hom
