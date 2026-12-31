module

public import OAI.Tactic.SAT.Check.Bundle

/-! # External table links -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-- Match one chunk of external tables to a bundle.
A chunk has offset `base` within the global literal column, so
we quantify over compatible literal columns. -/
def Linked (c : Config) (b : Bundle) (base nr nl : Nat)
    (r : Col (Codec.width Row)) (l : Col 32) : Prop :=
  ∀ k M (f : Nat → Lit), (∀ i, i < nl → f (base + i) = l i) →
    (Holds ⟨nr, fun i => Codec.decode (r i), f⟩ k M ↔ b.Claim c k M)

namespace DB

variable {c : Config}

/-- For each clause, offset of its start within the literal chunk,
and whether it represents an empty clause. -/
def offsets (d : DB c) : Vec d.size (W × Bool) :=
  ((Vec.iota d.rows 32).pair d.atoms.fst).keep d.starts d.size

def lengths (d : DB c) : Vec d.size W :=
  let a := d.offsets
  let z := a.fst
  let stop := (Vec.initial d.size (d.size-1)).mux z.next (.lit d.size 32 d.rows)
  a.snd.mux (.lit d.size 32 0) (stop.sub z)

def interface (d : DB c) (base : Nat) : Vec d.size Row :=
  let lo := c.decodeVec d.desc.fst.fst
  let hi := c.decodeVec d.desc.fst.snd
  let starts := (Vec.lit d.size 32 base).add d.offsets.fst
  ⟨((lo.pair hi).pair (starts.pair (d.lengths.pair d.desc.snd))).raw⟩

def checkInterface (d : DB c) (base nr nl r l : Nat) : Bool :=
  Nat.beq nr d.size &&
  Nat.beq nl d.rows &&
  Nat.ble (base + nl + 1) (Vertical.one 32) &&
  (d.atoms.fst.imp (d.starts.and d.starts.ends)).all &&
  (d.interface base).matchesVec (n := d.size) (m := nr) ⟨r⟩ &&
  (d.atoms.snd.setWidth 32).matchesVec (m := nl) ⟨l⟩

/-! ## Row fields of the generated interface -/

private noncomputable def length (d : DB c) (u : Nat) :=
  let a := d.starts.offset u
  if (d.atoms.read a).1 then 0 else d.starts.offset (u+1) - a

variable {d : DB c} {u base : Nat}

private theorem read_offsets (hd : d.Shape) (hu : u < d.size) :
    d.offsets.read u =
      (BitVec.ofNat 32 (d.starts.offset u), (d.atoms.read (d.starts.offset u)).1) := by
  obtain ⟨hi, hs, hr⟩ := hd.offset_spec hu
  rw [offsets]
  conv => lhs; arg 2; rw [← hr]
  rw [Vec.read_keep hi hs (by rw [hr]; exact hu), Vec.read_pair hi,
    Vec.read_iota hi, Vec.read_fst hi]

private theorem ofNat_sub {a b : Nat} (h : a < b) :
    BitVec.ofNat 32 b - BitVec.ofNat 32 a = BitVec.ofNat 32 (b-a) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  rw [Nat.add_sub_cancel_left, Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem read_lengths (hd : d.Shape) (hu : u < d.size) :
    d.lengths.read u = BitVec.ofNat 32 (d.length u) := by
  simp only [lengths, length, Vec.read_mux hu, Vec.read_sub hu, Vec.read_initial,
    Vec.read_next, Vec.read_snd hu, Vec.read_fst hu, Vec.read_lit hu,
    read_offsets hd hu]
  split
  · rfl
  · rw [← ofNat_sub (hd.gap hu)]
    split
    · have h : u+1 < d.size := by omega
      rw [Vec.read_fst h, read_offsets hd h]
    · rw [show u+1 = d.size by omega, hd.offset_last]

private theorem read_row {n : Nat} (x : Vec n ((W × W) × W × W × Bool)) :
    (⟨x.raw⟩ : Vec n Row).read u =
      (let t := x.read u; ⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩) := rfl

private theorem read_interface (hd : d.Shape) (hu : u < d.size) :
    (d.interface base).read u =
      ⟨c.decode (d.desc.read u).1.1, c.decode (d.desc.read u).1.2,
        BitVec.ofNat 32 (base + d.starts.offset u),
        BitVec.ofNat 32 (d.length u), (d.desc.read u).2⟩ := by
  simp only [interface, read_row, Vec.read_pair hu, Vec.read_add hu,
    Vec.read_lit hu, Config.read_decodeVec hu, Vec.read_fst hu, Vec.read_snd hu,
    read_offsets hd hu, read_lengths hd hu, BitVec.ofNat_add]

/-! ## Literal ranges -/

private def Proper (d : DB c) : Prop :=
  ∀ i, i < d.rows → (d.atoms.read i).1 → d.starts.read i ∧ d.starts.ends.read i

private theorem bottom_eq {i : Nat} (hd : d.Shape) (hp : Proper d)
    (hu : u < d.size) (hi : i < d.rows) (hg : d.starts.group i = u) :
    (d.atoms.read i).1 = (d.atoms.read (d.starts.offset u)).1 := by
  rcases Nat.lt_or_eq_of_le ((hd.interval hu).mp ⟨hi, hg⟩).1 with h | rfl
  · obtain ⟨hj, hs, hr⟩ := hd.offset_spec hu
    have he := ((Vec.group_start hs).trans hr).trans hg.symm
    obtain ⟨hne, hns⟩ := hd.inside hi he h
    exact (Bool.eq_false_iff.mpr (fun hb => hns (hp i hi hb).1)).trans
      (Bool.eq_false_iff.mpr (fun hb => hne (hp _ hj hb).2)).symm
  · rfl

private theorem length_le (hd : d.Shape) (hu : u < d.size) :
    d.starts.offset u + d.length u ≤ d.rows := by
  have := hd.gap hu
  have := hd.offset_le (show u+1 ≤ d.size from hu)
  simp only [length]
  split <;> omega

private theorem literal_interval {i : Nat} (hd : d.Shape) (hp : Proper d)
    (hu : u < d.size) :
    (d.starts.offset u ≤ i ∧ i < d.starts.offset u + d.length u) ↔
      (i < d.rows ∧ d.starts.group i = u) ∧ (d.atoms.read i).1 = false := by
  have hb (h : i < d.rows ∧ d.starts.group i = u) :
      (d.atoms.read i).1 = false ↔ (d.atoms.read (d.starts.offset u)).1 = false := by
    rw [bottom_eq hd hp hu h.1 h.2]
  rw [and_congr_right hb, hd.interval hu]
  simp only [length]
  split
  next h => rw [h, Bool.true_eq_false, and_false, iff_false]; omega
  next h =>
    rw [and_iff_left (Bool.eq_false_iff.mpr h)]
    have := hd.gap hu
    omega

private theorem addresses {a len : Nat} (h : base + (a + len) < 2^32) (P : Nat → Prop) :
    (∃ j : W, j < BitVec.ofNat 32 len ∧ P (BitVec.ofNat 32 (base+a) + j).toNat) ↔
    (∃ i, (a ≤ i ∧ i < a+len) ∧ P (base+i)) := by
  have addr (j : W) (hj : j.toNat < len) :
      (BitVec.ofNat 32 (base+a) + j).toNat = base + (a+j.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show base+a < 2^32 by omega), Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have hlen : (BitVec.ofNat 32 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.lt_def, hlen]
  constructor
  · rintro ⟨j, hj, hp⟩
    rw [addr j hj] at hp
    exact ⟨a+j.toNat, by omega, hp⟩
  · rintro ⟨i, ⟨ha, hi⟩, hp⟩
    let j := BitVec.ofNat 32 (i-a)
    have hj : j.toNat = i-a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hj' : j.toNat < len := by omega
    refine ⟨j, hj', ?_⟩
    rw [addr j hj', hj, Nat.add_sub_of_le ha]
    exact hp

/-! ## Semantic agreement -/

variable {k : W} {M : Model} {f : Nat → Lit}

private theorem quant_congr {α : Type} {b : Bool} {p q : α → Prop}
    (h : ∀ a, p a ↔ q a) : quant b p ↔ quant b q := by
  have : p = q := funext fun a => propext (h a)
  rw [this]

private theorem interface_iff (hd : d.Shape) (hp : Proper d)
    (hsize : base + d.rows < 2^32)
    (hf : ∀ i, i < d.rows → f (base+i) = (d.atoms.read i).2.setWidth 32)
    (hu : u < d.size) :
    (let r := (d.interface base).read u
     r.Active k → r.Valid f M) ↔ d.ValidAt k M u := by
  rw [read_interface hd hu, ValidAt]
  apply imp_congr_right
  intro _
  change quant (d.desc.read u).2 (fun s =>
    ∃ j : W, j < BitVec.ofNat 32 (d.length u) ∧ M.val s
      (f (BitVec.ofNat 32 (base + d.starts.offset u) + j).toNat)) ↔ _
  apply quant_congr
  intro s
  have := length_le hd hu
  refine (addresses (by omega) (fun i => M.val s (f i))).trans ?_
  refine exists_congr fun i => ?_
  rw [literal_interval hd hp hu, eval, and_assoc, and_assoc]
  exact and_congr_right fun hi => by rw [hf i hi]

private theorem checkInterface_sound {nr nl r l : Nat} (hd : d.Shape)
    (h : d.checkInterface base nr nl r l)
    (hf : ∀ i, i < nl → f (base+i) = lane nl 32 l i) :
    Holds ⟨nr, fun i => Codec.decode (lane nr _ r i), f⟩ k M ↔ d.Valid k M := by
  simp only [checkInterface, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Vertical.one_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hs⟩, hb⟩, hr⟩, hl⟩ := h
  have hp : Proper d := by
    intro i hi
    have := Vec.of_all hb hi
    rw [Vec.read_imp hi, Vec.read_fst hi, Vec.read_and] at this
    exact this
  have hf' (i) (hi : i < d.rows) :
      f (base+i) = (d.atoms.read i).2.setWidth 32 := by
    have := Vec.read_match hl hi
    rw [Vec.read_setWidth hi, Vec.read_snd hi] at this
    exact (hf i hi).trans this.symm
  simp only [Holds, Valid]
  refine forall_congr' fun u => imp_congr_right fun hu => ?_
  have he : Codec.decode (lane d.size _ r u) = (d.interface base).read u :=
    (Vec.read_match hr hu).symm
  rw [he]
  exact interface_iff hd hp hs hf' hu

end DB

def checkLink (c : Config) (b : Bundle) (base nr nl r l : Nat) : Bool :=
  b.checkShape && (b.db c).checkInterface base nr nl r l

theorem checkLink_sound (c : Config) (b : Bundle) (base nr nl r l : Nat)
    (h : checkLink c b base nr nl r l = true) :
    Linked c b base nr nl (lane nr _ r) (lane nl 32 l) := by
  rw [checkLink, Bool.and_eq_true] at h
  intro k M f hf
  rw [Bundle.claim_iff h.1]
  exact DB.checkInterface_sound (Bundle.shape c h.1) h.2 hf

end OAI.Tactic.SAT.Check
