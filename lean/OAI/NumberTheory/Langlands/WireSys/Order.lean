module

public import OAI.NumberTheory.Langlands.WireSys.Image
public import OAI.NumberTheory.Langlands.RawPP.PPClosure

/-!
# Subsystem order properties

In particular, the forgetful map from wire subsystems to predicate subsystems
preserves joins. Thus when generating from subsystems, ordinary PP operations
suffice (cylinders can be passed inside).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C} {ι : Sort*}

namespace Sub

theorem toClosed_iSup (U : ι → S.Sub) :
    (⨆ i, U i).toClosed = ⨆ i, (U i).toClosed := by
  let W := ⨆ i, (U i).toClosed
  have hw (i : ι) : (U i).toClosed ≤ W := le_iSup (fun i => (U i).toClosed) i
  let V : S.Sub := {
    toClosed := W
    cyl := by
      intro Y
      have h : W ≤ (S.ten.cylHom Y).comap (W.pull (tRight Y)) :=
        iSup_le fun i _ _ hp => hw i ((U i).cyl Y hp)
      exact fun _ _ hp => h hp }
  apply le_antisymm
  · change (⨆ i, U i) ≤ V
    exact iSup_le fun i => hw i
  · exact iSup_le fun i => le_iSup U i

theorem mem_iSup_of_directed [Nonempty ι] {U : ι → S.Sub} (hd : Directed (· ≤ ·) U)
    {p : S.pred X} :
    (⨆ i, U i).mem p ↔ ∃ i, (U i).mem p := by
  rw [toClosed_iSup]
  exact RawPP.Closed.mem_iSup_of_directed hd

end Sub

namespace Emb

variable (f : S.Emb T)

theorem gc_image_comap : GaloisConnection f.image f.comap :=
  fun _ _ => image_le_iff

theorem image_mono : Monotone f.image := f.gc_image_comap.monotone_l

theorem comap_mono : Monotone f.comap := f.gc_image_comap.monotone_u

@[simp] theorem image_le_image_iff {U V : S.Sub} : f.image U ≤ f.image V ↔ U ≤ V := by
  rw [image_le_iff, comap_image]

theorem image_le_range (U : S.Sub) : f.image U ≤ f.range := by
  rw [← image_top]
  exact f.image_mono le_top

theorem image_comap (V : T.Sub) : f.image (f.comap V) = V ⊓ f.range := by
  refine le_antisymm (le_inf (image_le_iff.mpr le_rfl) (image_le_range ..)) ?_
  rintro X q ⟨hq, p, rfl⟩
  exact ⟨p, hq, rfl⟩

@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc_image_comap.l_bot

theorem image_sup (U V : S.Sub) : f.image (U ⊔ V) = f.image U ⊔ f.image V :=
  f.gc_image_comap.l_sup

theorem image_iSup (U : ι → S.Sub) : f.image (⨆ i, U i) = ⨆ i, f.image (U i) :=
  f.gc_image_comap.l_iSup

@[simp] theorem image_adjoin (p : S.pred X) : f.image (S.adjoin p) = T.adjoin (f p) := by
  apply le_antisymm
  · rw [image_le_iff, adjoin_le, mem_comap]
    exact mem_adjoin _
  · rw [adjoin_le, app_mem_image]
    exact mem_adjoin _

end Emb

/-- Induction on generated cuts. -/
@[elab_as_elim] theorem span_induction {s : ∀ {X}, S.pred X → Prop}
    {motive : ∀ {X} (p : S.pred X), (S.span s).mem p → Prop}
    (mem : ∀ {X} (p : S.pred X) (h : s p), motive p (mem_span h))
    (top : ∀ {X}, motive (⊤ : S.pred X) (S.span s).top)
    (bot : ∀ {X}, motive (⊥ : S.pred X) (S.span s).bot)
    (inf : ∀ {X} {p q : S.pred X} {hp hq}, motive p hp → motive q hq →
      motive (p ⊓ q) ((S.span s).inf hp hq))
    (sup : ∀ {X} {p q : S.pred X} {hp hq}, motive p hp → motive q hq →
      motive (p ⊔ q) ((S.span s).sup hp hq))
    (map : ∀ {X Y : C} (f : Mor X Y) {p hp}, motive p hp →
      motive (S.map f p) ((S.span s).map f hp))
    (pre : ∀ {X Y : C} (f : Mor X Y) {p hp}, motive p hp →
      motive (S.pre f p) ((S.span s).pre f hp))
    (cyl : ∀ (Y : C) {X} {p : S.pred X} {hp}, motive p hp →
      motive (S.ten.cyl Y p) ((S.span s).cyl Y hp))
    {x : S.pred X} (hx : (S.span s).mem x) : motive x hx := by
  let V : S.Sub := {
    mem := fun p => ∃ h, motive p h
    top := ⟨_, top⟩
    bot := ⟨_, bot⟩
    inf := fun ⟨_, hp⟩ ⟨_, hq⟩ => ⟨_, inf hp hq⟩
    sup := fun ⟨_, hp⟩ ⟨_, hq⟩ => ⟨_, sup hp hq⟩
    map := fun f _ ⟨_, hp⟩ => ⟨_, map f hp⟩
    pre := fun f _ ⟨_, hp⟩ => ⟨_, pre f hp⟩
    cyl := fun Y _ _ ⟨_, hp⟩ => ⟨_, cyl Y hp⟩ }
  have h : S.span s ≤ V := span_le.mpr fun _ p hp => ⟨_, mem p hp⟩
  obtain ⟨_, hm⟩ := h hx
  exact hm

end OAI.NumberTheory.Langlands.WireSys
