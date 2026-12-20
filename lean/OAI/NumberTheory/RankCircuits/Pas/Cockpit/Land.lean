/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Across

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Landing
open NSA Growth Square HX Pas
set_option synthInstance.maxSize 4096

variable {z : Archive} {s : Slot} {p : HPrime} {m : Mode}
variable (d : Landing z s p m)

lemma flies {A} (ha : z.main.OkLocal A) (d : Landing z s p m) :
    z.main.Flies s p m m A :=
  z.main.flies_coherent ha ((test_still d.test).coherent _) le_rfl le_rfl _


def deck (d : Landing z s p m) : Deck z p (z.main.Y s p m) where
  spin := z.main.fly s p m m
  legal := by legal
  test := d.test
  spin_one := z.main.fly_one d.slot d.prime d.mode.valid
  spin_add ha hb := z.main.fly_add d.slot d.prime d.mode.valid d.mode.valid
    (d.flies ha) (d.flies hb)
  spin_mul ha hb := z.main.fly_mul d.slot d.prime d.mode.valid d.mode.valid d.mode.valid
    (d.flies ha) (d.flies hb)

lemma spin (A) : d.deck.spin A = z.main.fly s p m m A := rfl
lemma depth (e) : d.deck.depth e = z.main.powY s p m e := rfl

@[legal] theorem legal_deck : Legal (@deck z) := by unfold deck; legal

lemma wind (T : Torch z) {u : Swarm z} (hu : Cooled p u) :
    d.deck.wind T u = T.hot s p m u := by
  apply Obj.Iso.hom_injective
  rw [Deck.wind_hom T d.deck hu, T.hot_hom d hu]
  rfl

lemma link_res {t : Slot} (ht : t ≤ s) (e : Landing z t p m) :
    d.deck.Link e.deck (z.main.resY s t p m) :=
  fun _ ha => z.main.resY_fly d.slot ht d.prime d.mode.valid d.mode.valid (d.flies ha)

lemma link_rad (a) :
    d.deck.Link d.deck (z.main.radY s p m a) :=
  fun _ ha => z.main.radY_fly d.slot d.prime d.mode.valid d.mode.valid (d.flies ha) a


/-- Vertical Lens. -/
def vlDeck (d : Landing z s p m) (e : ℕˢ) :
    Deck z p (z.main.powY s p m e).range.quo :=
  d.deck.quo _ (d.deck.link_depth e).closed_range

@[legal] theorem legal_vlDeck : Legal (@vlDeck z) := by unfold vlDeck; legal

lemma link_vl (e) :
    d.deck.Link (d.vlDeck e) (z.main.powY s p m e).range.proj :=
  d.deck.link_quo ..

lemma vl_depth (e) : (d.vlDeck e).depth e = 0 := by
  apply right_epi (z.main.powY s p m e).range.proj_surjective
  rw [← (d.link_vl e).depth e,d.depth]
  ext x
  simp only [Hom.comp_apply,Hom.zero_apply]
  rw [← Hom.mem_ker,Obj.Sub.proj_ker]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Landing
