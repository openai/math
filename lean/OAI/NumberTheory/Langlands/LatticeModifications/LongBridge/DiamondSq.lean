module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Diamond
public import OAI.NumberTheory.Langlands.Sq.SqSquare

/-! Diamond from subquotients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

variable {C : Ac.{0}} [Abel C]
variable {U X Y Z O : C} {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {d : Mor Y Z}

private lemma through {q : Sq U O} {r : Sq U X}
    (a' : q.Square r (aid _) a) {x y} (h : q.has x y) : r.has x (a y) := by
  simpa using a' h

lemma diamond_sq {q : Sq U O} {r : Sq U X} {s : Sq U Y} {t : Sq U Z}
    (a' : q.Square r (aid _) a) (b' : q.Square s (aid _) b)
    (c' : r.Square t (aid _) c) (d' : s.Square t (aid _) d)
    (hh : q.hi = r.hi ⊓ s.hi) (hl : q.lo = r.lo ⊓ s.lo)
    (gh : t.hi = r.hi ⊔ s.hi) (gl : t.lo = r.lo ⊔ s.lo) :
    Diamond a b c d := by
  refine Diamond.elements.mpr ⟨?_, ?_, ?_⟩
  · intro v ha hb
    obtain ⟨x,h⟩ := q.exists_has v
    have h1 := through a' h
    have h2 := through b' h
    rw [ha] at h1
    rw [hb] at h2
    refine q.uniq h (q.mem_lo.mp ?_)
    rw [hl]
    exact ⟨r.mem_lo.mpr h1,s.mem_lo.mpr h2⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨u,hu⟩ := r.exists_has x
      obtain ⟨v,hv⟩ := s.exists_has y
      have hd : u - v ∈ t.lo := t.mem_lo.mpr (by
        simpa [e] using t.has_sub (through c' hu) (through d' hv))
      rw [gl, Sb.mem_sup] at hd
      obtain ⟨m,hm,n,hn,k⟩ := hd
      have eq : u - m = v + n := by
        rw [sub_eq_iff_eq_add, add_assoc, add_comm n, k, add_sub_cancel]
      have r1 : r.has (u - m) x := by simpa using r.has_sub hu (r.mem_lo.mp hm)
      have r2 : s.has (u - m) y := by rw [eq]; simpa using s.has_add hv (s.mem_lo.mp hn)
      have h : u - m ∈ q.hi := by rw [hh]; exact ⟨r.in_hi r1,s.in_hi r2⟩
      obtain ⟨w,hw⟩ := q.mem_hi.mp h
      exact ⟨w,r.uniq (through a' hw) r1,s.uniq (through b' hw) r2⟩
    · rintro ⟨w,rfl,rfl⟩
      obtain ⟨_,h⟩ := q.exists_has w
      exact t.uniq (through c' (through a' h)) (through d' (through b' h))
  · intro z
    obtain ⟨w,h⟩ := t.exists_has z
    have m := t.in_hi h
    rw [gh,Sb.mem_sup] at m
    obtain ⟨u,hu,v,hv,rfl⟩ := m
    obtain ⟨x,hx⟩ := r.mem_hi.mp hu
    obtain ⟨y,hy⟩ := s.mem_hi.mp hv
    have k := t.has_add (through c' hx) (through d' hy)
    exact ⟨x,-y,by simpa using t.uniq k h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
