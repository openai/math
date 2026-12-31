module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDepot

/-!
# An exact billing bridge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


variable {C : Ac} [Abel C] {X Y : C}

/--
A bridge through bills and cash. On a range (thin) the two
presentations have the same kernel. We can use a wider range
for computations if one kernel inclusion persists there.
-/
structure Post (X Y : C) where
  cash : Mor X X
  bill : Mor X Y
  floor : Sb Y
  thin : Sb X
  full : bill.pull floor ⊓ thin = cash.pull ⊥ ⊓ thin

namespace Post
variable (p : Post X Y)

abbrev range := p.cash.push p.thin

def raise (u : Sb X) := p.cash.pull u ⊓ p.thin
lemma raises (u) : p.raise u ≤ p.thin := inf_le_right
lemma pays {u} (h : u ≤ p.range) : p.cash.push (p.raise u) = u := by
  rw [raise, inf_comm, p.cash.push_inf_pull, inf_eq_right.mpr h]

def send (u) := p.bill.push (p.raise u) ⊔ p.floor
lemma floor_le (u) : p.floor ≤ p.send u := le_sup_right

lemma mono : Monotone p.send := fun _ _ h =>
  sup_le_sup (p.bill.push_mono (inf_le_inf (p.cash.pull_mono h) le_rfl)) le_rfl

def Shield (w) := p.thin ≤ w ∧ p.cash.pull ⊥ ⊓ w ≤ p.bill.pull p.floor

lemma shield : p.Shield p.thin := ⟨le_rfl, by rw [← p.full]; exact inf_le_left⟩

lemma pays_wide {w t} (hw : p.Shield w) (ht : t ≤ w) {u} (h : u ≤ p.range)
    (hle : p.cash.push t ≤ u) :
    p.bill.push t ≤ p.send u := by
  rw [Mor.push_le_iff, send, p.bill.pull_sup_push]
  calc
    t ≤ p.cash.pull u ⊓ w := le_inf (Mor.push_le_iff.mp hle) ht
    _ = p.raise u ⊔ p.cash.pull ⊥ ⊓ w := by
      rw [← sup_inf_assoc_of_le _ ((p.raises _).trans hw.1), p.cash.pull_bot,
        ← p.cash.pull_push, p.pays h]
    _ ≤ _ := sup_le_sup le_rfl hw.2

lemma covers {w t} (hw : p.Shield w) (ht : t ≤ w) {u}
    (h : u ≤ p.cash.push t) :
    p.send u ≤ p.bill.push t ⊔ p.floor := by
  refine sup_le ?_ le_sup_right
  rw [Mor.push_le_iff, p.bill.pull_sup_push]
  calc
    _ ≤ p.cash.pull (p.cash.push t) ⊓ w := inf_le_inf (p.cash.pull_mono h) hw.1
    _ = t ⊔ p.cash.pull ⊥ ⊓ w := by rw [Mor.pull_push, Mor.pull_bot, sup_inf_assoc_of_le _ ht]
    _ ≤ _ := sup_le_sup le_rfl hw.2

lemma send_push {t} (ht : t ≤ p.thin) :
    p.send (p.cash.push t) = p.bill.push t ⊔ p.floor :=
  le_antisymm (p.covers p.shield ht le_rfl)
    (sup_le (p.pays_wide p.shield ht (p.cash.push_mono ht) le_rfl) (p.floor_le _))

lemma bot : p.send ⊥ = p.floor := by simpa using p.send_push bot_le

def read (v) := p.cash.push (p.bill.pull v ⊓ p.thin)
lemma reads (v) : p.read v ≤ p.range := p.cash.push_mono inf_le_right

lemma read_mono : Monotone p.read := fun _ _ h =>
  p.cash.push_mono (inf_le_inf (p.bill.pull_mono h) le_rfl)

lemma exact_read (u) : p.bill.pull (p.send u) ⊓ p.thin = p.raise u := by
  rw [send, Mor.pull_sup_push, sup_inf_assoc_of_le _ (p.raises u), p.full]
  exact sup_eq_left.mpr (inf_le_inf (p.cash.pull_mono bot_le) le_rfl)

lemma read_send {u} (h : u ≤ p.range) : p.read (p.send u) = u := by
  rw [read, exact_read, pays _ h]

lemma reflect {u u'} (h : u ≤ p.range) (h' : u' ≤ p.range)
    (le : p.send u ≤ p.send u') : u ≤ u' :=
  (p.read_send h).symm.trans_le ((p.read_mono le).trans (p.read_send h').le)

lemma send_read {v} (hv : v ∈ Icc p.floor (p.send p.range)) : p.send (p.read v) = v := by
  have := hv.2
  rw [range, p.send_push le_rfl] at this
  rw [read, p.send_push inf_le_right, inf_comm, Mor.push_inf_pull,
    inf_comm, inf_sup_assoc_of_le _ hv.1, inf_eq_left.mpr this]

lemma exists_read {l h v} (hle : l ≤ h) (hhi : h ≤ p.range)
    (hv : v ∈ Icc (p.send l) (p.send h)) :
    ∃ u ∈ Icc l h, v = p.send u := by
  refine ⟨p.read v, ⟨?_,?_⟩, (p.send_read ⟨(p.floor_le _).trans hv.1, hv.2.trans (p.mono hhi)⟩).symm⟩
  · exact (p.read_send (hle.trans hhi)).ge.trans (p.read_mono hv.1)
  · exact (p.read_mono hv.2).trans (p.read_send hhi).le

lemma sup {u v} (hu : u ≤ p.range) (hv : v ≤ p.range) :
    p.send (u ⊔ v) = p.send u ⊔ p.send v := by
  rw [← p.pays hu, ← p.pays hv, ← Mor.push_sup, p.send_push (sup_le (p.raises _) (p.raises _)),
    p.send_push (p.raises _), p.send_push (p.raises _), Mor.push_sup]
  rw [sup_sup_sup_comm _ p.floor, sup_idem]

lemma inf {u v} (hu : u ≤ p.range) (hv : v ≤ p.range) :
    p.send (u ⊓ v) = p.send u ⊓ p.send v := by
  let w := p.send u ⊓ p.send v
  have hw : p.send (p.read w) = w :=
    p.send_read ⟨le_inf (p.floor_le _) (p.floor_le _), inf_le_left.trans (p.mono hu)⟩
  exact le_antisymm (le_inf (p.mono inf_le_left) (p.mono inf_le_right)) (hw.ge.trans (p.mono
    (le_inf ((p.read_mono inf_le_left).trans (p.read_send hu).le)
            ((p.read_mono inf_le_right).trans (p.read_send hv).le))))

lemma slide (f : Mor X X) (g : Mor Y Y) (ft : f.push p.thin ≤ p.thin)
    (gf : g.push p.floor ≤ p.floor)
    (fc : ∀ t, f.push (p.cash.push t) = p.cash.push (f.push t))
    (gb : ∀ t, g.push (p.bill.push t) = p.bill.push (f.push t)) {u} (hu : u ≤ p.range) :
    g.push (p.send u) ≤ p.send (f.push u) := by
  rw [← p.pays hu, p.send_push (p.raises _), fc,
    p.send_push ((f.push_mono (p.raises _)).trans ft), Mor.push_sup, gb]
  exact sup_le_sup le_rfl gf

variable [EMeasured C]

lemma eGap {u v} (hu : u ≤ p.range) (hv : v ≤ p.range) :
    (elen C).eGap (p.send u) (p.send v) = (elen C).eGap u v := by
  apply le_antisymm
  · exact ((elen _).eGap_sup ..).trans (((elen _).eGap_push ..).trans
      (((elen _).eGap_inf ..).trans ((elen _).eGap_pull ..)))
  · conv_lhs => rw [← p.read_send hu, ← p.read_send hv]
    exact ((elen _).eGap_push ..).trans (((elen _).eGap_inf ..).trans ((elen _).eGap_pull ..))

open Crystal
variable {ι : Type*} [Fintype ι] (x : Screen ι X)

def photo (h : x.hi ≤ p.range) : Screen ι Y where
  B := x.B
  B_pos := x.B_pos
  u := x.u
  u_pos := x.u_pos
  mask s := p.send (x.mask s)
  eGap hs ht := (p.eGap ((x.le_hi hs).trans h) ((x.le_hi ht).trans h)).trans (x.eGap hs ht)

lemma cost (h : x.hi ≤ p.range) {u} (hu : u ≤ x.hi) {s} (hs : MeasurableSet s) :
    (p.photo x h).cost (p.send u) s = x.cost u s := by
  rw [Screen.cost, Screen.cost, ← p.eGap (hu.trans h) ((x.le_hi hs.compl).trans h)]
  rfl

end Post

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
