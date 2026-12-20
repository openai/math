/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Taxi
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square Igneous Freeze HX HX.Obj
set_option synthInstance.maxSize 4096


lemma Across.push {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} {f : X ⟶ₕ Y}
    {a b} (h : Across f a b) (hf : f.Surjective) (F : X.Flag) :
    hf.push (a • F) = b • hf.push F := by
  rw [Flag.smul_eq, Flag.smul_eq]
  ext1
  rw [Hom.Surjective.cut_push,Iso.cut_move,Iso.cut_move,Hom.Surjective.cut_push,
    ← Hom.image_comp,h.eq,Hom.image_comp]


variable {z : Archive}

abbrev SlotDriver (z : Archive) := (s : Slot) → (z.main.X s).Aut
abbrev DeckDriver (z : Archive) := (p : HPrime) → (X : z.main.H.Obj) → Deck z p X → X.Aut

structure Convoy (w : DeckDriver z) : Prop where
  regular : Legal w
  across {p X Y} {K : Deck z p X} {L : Deck z p Y} {f} :
    K.Link L f → Across f (w p X K) (w p Y L)


structure Caravan (u : SlotDriver z) (w : DeckDriver z) : Prop
    extends Convoy w where
  coldReg : Legal u
  cabin {s t f} : CabinLink z f → Across f (u s) (u t)
  taxi {s p m} (d : Landing z s p m) : d.Taxi (u s) (w p _ d.deck)


variable {u v : SlotDriver z} {w w' : DeckDriver z}

namespace Convoy

lemma one (z : Archive) : Convoy (z:=z) fun _ _ _ => 1 :=
  ⟨by legal,fun _ => Across.one _⟩

lemma mul (h : Convoy w) (k : Convoy w') :
    Convoy fun p X K => w p X K * w' p X K :=
  ⟨by have l : Legal w := h.regular; have m : Legal w' := k.regular; legal, fun i => (h.across i).mul (k.across i)⟩

lemma inv (h : Convoy w) :
    Convoy fun p X K => (w p X K)⁻¹ :=
  ⟨by have l : Legal w := h.regular; legal, fun i => (h.across i).inv⟩

lemma retag [PlaceAPI] (h : Convoy w) (j) :
    Convoy fun p X K => w p X (K.retag j) :=
  ⟨by have l : Legal w := h.regular; legal, fun i => h.across (i.retag j)⟩

end Convoy

namespace Caravan
variable {s : Slot} {p : HPrime}

lemma neat (h : Caravan u w) (s) : Neat (u s) :=
  fun _ i => h.cabin i

/-- Reascribed to the vault type to keep actions inferrable. -/
abbrev _root_.OAI.NumberTheory.RankCircuits.Igneous.Freeze.Landing.vaultDeck (d : Landing z s p .canon) (e) :
    Deck z p (z.main.vault s p e) :=
  d.vlDeck e

lemma engrave (h : Caravan u w)
    (d : Landing z s p .canon) (e) (F : (z.main.X s).Flag) :
    z.main.engrave s p e (u s • F) =
      w p _ (d.vaultDeck e) • z.main.engrave s p e F := by
  unfold Station.engrave
  rw [(h.taxi d).dy]
  exact (h.across (d.link_vl e)).push _ _

lemma mul (h : Caravan u w) (k : Caravan v w') :
    Caravan (fun s => u s * v s) (fun p X K => w p X K * w' p X K) :=
  ⟨h.toConvoy.mul k.toConvoy,
    by have l : Legal u := h.coldReg; have m : Legal v := k.coldReg; legal,
    fun i => (h.cabin i).mul (k.cabin i), fun d => (h.taxi d).mul (k.taxi d)⟩

lemma inv (h : Caravan u w) :
    Caravan (fun s => (u s)⁻¹) (fun p X K => (w p X K)⁻¹) :=
  ⟨h.toConvoy.inv, by have l : Legal u := h.coldReg; legal,
    fun i => (h.cabin i).inv, fun d => (h.taxi d).inv⟩

lemma one (z : Archive) :
    Caravan (z:=z) (fun _ => 1) (fun _ _ _ => 1) := by
  refine ⟨.one _,by legal,fun _ => Across.one _, fun d => ?_⟩
  exact (z.main.home _ _).spec_id d.prime


@[legal] theorem legal_vaultDeck :
    Legal (@Landing.vaultDeck z) := by unfold Landing.vaultDeck; legal

variable (T : Torch z) {k : Steps z}

lemma wind {a} (ha : Safe a) :
    Caravan (fun s => T.cold s a) (fun _ _ K => K.wind T a) :=
  ⟨⟨by legal,fun h => h.wind T a⟩, by legal, fun h => h.cold T a, fun d => d.taxi_cold T ha⟩

lemma gun (hk : LoadsRaw k) :
    Caravan (fun s => T.gun s k) (fun _ _ K => K.gun T k) :=
  wind T (hk.safe_rock T)

lemma mast (hk : LoadsRaw k) :
    Caravan (fun s => T.mast s k) (fun _ _ K => K.mast T k) :=
  wind T (hk.safe_flag T)

variable {n : ℕˢ} {x : HP z.Spect (HFin n)}

lemma roll (hk : Ready x k) :
    Caravan (fun s => T.roll s x k) (fun _ _ K => K.roll T x k) :=
  ⟨⟨by legal,fun h => h.roll T x k⟩, by legal, fun h => h.roll T x k, fun d => d.taxi_roll T hk⟩

lemma swing {w} (hw : Ready x (tickMany w)) :
    Caravan (fun s => T.swing s x w) (fun _ _ K => K.swing T x w) :=
  roll T hw
