module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Auxiliary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

def Tidy (p : Primes) (o : Option Primes) (L : Level) : Prop :=
  ∀ q, o = some q → q ≠ p ∧ L q = flag q 1

variable {p q : Primes} {L L' : Level} {o : Option Primes}

lemma tidy_none : Tidy p none L := by intro _; simp

lemma tidy_some (h : q ≠ p) (l : L q = flag q 1) : Tidy p (some q) L := by
  rintro _ ⟨⟩; exact ⟨h,l⟩

lemma Tidy.plug (t : Tidy p o L) (n : ℕ) : Tidy p o (plug p n L) := by
  intro q e
  obtain ⟨h,l⟩ := t q e
  exact ⟨h,(plug_ne _ _ h).trans l⟩

lemma Tidy.dress (t : Tidy p o L) {Q : Finset Primes} (far : ∀ q, o = some q → q ∉ Q) (d) :
    Tidy p o (dress Q d L) := by
  intro q e
  rw [dress_out (far q e)]
  exact t q e

namespace Bay

def slip (b : Bay p) (L : Level) : Option Primes → Submodule ℤ_[p] b.H
  | none => b.pier L
  | some q => b.pier L ⊓ newSpace ℤ_[p] b.H q 1

variable (b : Bay p)

@[simp] lemma slip_none : b.slip L none = b.pier L := rfl

lemma mem_slip {x : b.H} :
    x ∈ b.slip L o ↔ Fixed L x ∧ ∀ q, o = some q → New q 1 x := by
  cases o
  · simp; rfl
  · simp; rfl

lemma slip_over {y : b.sea} (m : y ∈ Wave.over (QL p) (b.slip L o)) :
    Fixed L y ∧ ∀ q, o = some q → New q 1 y :=
  ⟨Wave.fixed.mpr (fun z => (b.mem_slip.mp (m z)).1),
    fun q e => Wave.new.mpr (fun z => (b.mem_slip.mp (m z)).2 q e)⟩

lemma slip_le : b.slip L o ≤ b.pier L := fun _ hx => (b.mem_slip.mp hx).1

lemma slip_anti (h : L ≤ L') : b.slip L' o ≤ b.slip L o := fun _ hx =>
  have ⟨f,k⟩ := b.mem_slip.mp hx
  b.mem_slip.mpr ⟨f.mono h,k⟩

lemma slip_tr : Holds b.tr (b.slip L o) := by
  intro g _ hx
  obtain ⟨f,k⟩ := b.mem_slip.mp hx
  exact b.mem_slip.mpr ⟨b.holds_tr L g f,
    fun q e => (k q e).map _ (b.tr_ga g)⟩

lemma slip_here (far : ∀ r, o = some r → r ≠ q) (u : Kq q)
    (st : ∀ x : b.H, Fixed L x → Fixed L (hereK q u • x)) :
    ∀ x ∈ b.slip L o, hereK q u • x ∈ b.slip L o := by
  intro x hx
  obtain ⟨f,k⟩ := b.mem_slip.mp hx
  exact b.mem_slip.mpr ⟨st x f, fun r e => (k r e).shift (evG_hereK_ne (far r e) u)⟩

lemma post_slip (g : L.Good) : b.Post (b.slip L o) :=
  ⟨⟨_,g,b.slip_le⟩,b.slip_tr⟩

variable [Chebot] [Cofree]

lemma spills_slip (c : Calm p L) (t : Tidy p o L) :
    Spills (b.slip L o) := by
  cases o with
  | none => exact b.spills c
  | some q =>
    obtain ⟨ne,l⟩ := t q rfl
    rintro _ ⟨f,k⟩
    obtain ⟨y,fy,ky,e⟩ := b.cofree.divisible_new ne c.tame l 1 f k
    exact ⟨y,⟨fy,ky⟩,by simpa using e⟩

lemma surface (c : Calm p L) (c' : Calm p L') (t : Tidy p o L) (t' : Tidy p o L')
    (l : L' ≤ L) (nr : L.Normalizes L')
    {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps L.ka L'.ka g)
    (n : ℕ) {x} (m : x ∈ b.slip L o) (k : p.val • x = 0) :
    ∃ v ∈ b.slip L' o, p.val ^ (n+1) • v = 0 ∧
      p.val ^ n • (∑ i, ig (g i) • v) = x := by
  obtain ⟨y,my,rfl⟩ := (b.spills_slip c t).by_power n m
  have e : p.val ^ (n+1) • y = 0 := by rw [pow_succ', mul_smul, k]
  cases o with
  | none =>
    obtain ⟨v,mv,kv,z⟩ := b.cofree.trace c.tame c'.tame l nr r _ my e
    exact ⟨v,mv,kv,by rw [z]⟩

  | some q =>
    obtain ⟨ne,f⟩ := t q rfl
    obtain ⟨v,fv,nv,kv,z⟩ := b.cofree.trace_new ne c.tame c'.tame l nr f (t' q rfl).2
      r _ my.1 my.2 e
    exact ⟨v,⟨fv,nv⟩,kv,by rw [z]⟩

lemma sail {n} {Q : Finset Primes} (ok : GridOK p n Q) (st : Stock L)
    (t : Tidy p o L) (far : ∀ q, o = some q → q ∉ Q) :
    Sail b.wheel (b.j Q) n (b.slip (blank p (dress Q (p.val ^ n) L)) o) := by
  have c : Calm p (hiGrid p Q L) := (dress_stock st).calm p le_rfl
  have c' : Calm p (loGrid p n Q L) := (dress_stock st).calm p (by omega)
  refine ok.sail SymH.centered L _ (fun _ m => b.slip_le m) ?_
  intro x m f k
  have m' := b.mem_slip.mpr ⟨f,(b.mem_slip.mp m).2⟩
  obtain ⟨v,mv,kv,z⟩ := b.surface c c' ((t.dress far 1).plug 2)
    ((t.dress far _).plug _) (grid_le _ _ _ _) (grid_normalizes _) (ok.reps L) n m' k
  exact ⟨v,b.slip_anti (blank_le_plug _ _ _) mv,b.slip_le mv, kv,z⟩

lemma support_slip [Current] (st : Stock L) (t : Tidy p o L)
    {x} (hx : x ∈ b.slip (blank p L) o) :
    ∃ s : Finset b.packets,
      (∀ V ∈ s, b.Occurs (b.slip (blank p L) o) V) ∧ Supported b.tr s x := by
  obtain ⟨f,k⟩ := b.mem_slip.mp hx
  obtain ⟨n,hn,m⟩ := some_plug f x.centered 2
  have c := st.calm p hn
  obtain ⟨s,occ,sup⟩ := (b.post_slip c.good).support (b.spills_slip c (t.plug n))
    (b.mem_slip.mpr ⟨m,k⟩)
  exact ⟨s,fun _ hv => (occ _ hv).mono (b.slip_anti (blank_le_plug _ _ _)),sup⟩

end Bay

lemma Dry.vanish [Chebot] [Cofree] [Current] [TyphoonLaw]
    {b : Bay p} {n Q} (d : Dry b n Q) (hq : q ∈ Q)
    {x : b.H} (hx : New q 1 x) : x = 0 := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have ne := d.ne hq
  have c' := c.set ne (isOpen_flag q 1)
    ((center_le_cut q 1).trans (cut_le _ _))
  refine (b.post_slip c'.good).vanish (b.spills_slip c' (tidy_some ne (by simp))) ?_
    ⟨f.set hx.stable, hx⟩
  rintro V ⟨y,m,ny,e⟩
  exact d.harsh q hq V (e.st ne ny ((b.slip_over m).2 q rfl))
