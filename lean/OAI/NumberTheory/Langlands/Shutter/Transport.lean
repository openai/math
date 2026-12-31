module

public import OAI.NumberTheory.Langlands.Shutter.Persist
public import OAI.NumberTheory.Langlands.Shutter.Line

/-! Transport shutters along rank homomorphisms (e.g. cylinders). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Shutter

variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D}
  [Ranked (Sb X)] [Ranked (Sb Y)]
  (f : RankHom (Sb X) (Sb Y)) (a : Shutter X)

def map := (persists_hom f a).after

@[simp] lemma map_lit : (a.map f).lit = f a.lit := rfl
@[simp] lemma map_dim : (a.map f).dim = f a.dim := rfl
@[simp] lemma map_empty : map f ⊥ = ⊥ := ext (by simp) (by simp)
@[simp] lemma map_full : map f ⊤ = ⊤ := ext (by simp) (by simp)
@[simp] lemma map_compl : aᶜ.map f = (a.map f)ᶜ := rfl

lemma map_mono : Monotone (map f) := fun _ _ h => ⟨f.monotone h.1,f.monotone h.2⟩

variable {a} {b : Shutter X} {U : Sb X}

lemma Keeps.map (h : a.Keeps U) : (a.map f).Keeps (f U) := (persists_hom f a).keeps h

lemma Compat.map (h : a.Compat b) : (a.map f).Compat (b.map f) :=
  ⟨h.1.map _,h.2.map _⟩

lemma map_both (h : a.Compat b) : h.both.map f = (h.map f).both :=
  ext (map_inf _ _ _) (map_sup _ _ _)

variable {s : Strip} (l : Line X s)

def Line.map : Line Y s where
  pre x := (l.pre x).map f
  mono := (map_mono f).comp l.mono
  bot := by simp
  top := by simp

@[simp] lemma Line.pre_map (x) : (l.map f).pre x = (l.pre x).map f := rfl

@[simp] lemma Line.bin_map (i) : (l.map f).bin i = (l.bin i).map f :=
  (map_both f (l.compat i.hi i.lo).compl_right).symm

variable [RankCC (Sb X)] [RankCC (Sb Y)]
attribute [local instance] Ranked.completeLattice
variable {ι : Type*} {g : ι → Shutter X}

omit [RankCC (Sb X)] [RankCC (Sb Y)] in
lemma Cohere.map (h : Cohere g) : Cohere (fun i => (g i).map f) :=
  fun i j => (h i j).map _

lemma map_join (h : Cohere g) : h.join.map f = (h.map f).join :=
  ext (f.map_iSup _) (f.map_iInf _)

lemma map_meet (h : Cohere g) : h.meet.map f = (h.map f).meet :=
  ext (f.map_iInf _) (f.map_iSup _)

end OAI.NumberTheory.Langlands.Shutter
